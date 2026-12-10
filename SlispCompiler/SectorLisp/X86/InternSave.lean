import SectorLisp.X86.PairlisFrames
import SectorLisp.X86.BiosExecution

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

def internSave (st : State) := execute (.push (.reg .cx)) 1 st

theorem intern_save_registers (st : State) :
    (internSave st).regs .sp = st.regs .sp-2 ∧
    (∀ reg, reg ≠ .sp → (internSave st).regs reg = st.regs reg) ∧
    (internSave st).segments = st.segments ∧ (internSave st).flags = st.flags := by
  refine ⟨rfl,?_,rfl,rfl⟩
  intro reg notSp
  simp [internSave,SectorLisp.X86.execute,setReg,setIp,storeWord,setMemory,notSp]

theorem intern_save_memory (st : State) :
    (internSave st).memory = write16 st.memory
      (physical (st.segments .ss) (st.regs .sp-2)) (st.regs .cx) := rfl

/-- Actual PUSH CX189 saves the original CX at the decremented SS:SP. Its
stored token pointer is proved from the real store, not a desired stack word. -/
theorem intern_save_word (st : State) :
    loadWord (internSave st) .ss ((internSave st).regs .sp) = st.regs .cx := by
  unfold loadWord
  rw [(intern_save_registers st).1,(intern_save_registers st).2.2.1,intern_save_memory]
  exact write16_at _ _ _

/-- Exact two-byte write interval under the explicit 16-bit stack budget. -/
theorem intern_save_byte_frame {st : State} (ss : st.segments .ss = 0x7c0)
    (lower : 514 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    {p : Address} (outside : p.toNat < 31744+((st.regs .sp).toNat-2) ∨
      31744+(st.regs .sp).toNat ≤ p.toNat) : (internSave st).memory p = st.memory p := by
  have offset : (st.regs .sp-2).toNat = (st.regs .sp).toNat-2 := word_decrement_toNat (st.regs .sp) 2 (by omega)
  have point : (physical (st.segments .ss) (st.regs .sp-2)).toNat = 31744+((st.regs .sp).toNat-2) := by
    rw [ss,physical_boot_toNat,offset]
  rw [intern_save_memory]
  exact write16_interval_frame (address := physical (st.segments .ss) (st.regs .sp-2))
    (lower := 31744+((st.regs .sp).toNat-2)) (upper := 31744+(st.regs .sp).toNat)
    (by rw [point]; omega) (by rw [point]; omega) (by rw [point]; omega) outside

theorem intern_save_caller_word {st : State} (ss : st.segments .ss = 0x7c0)
    (lower : 514 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768) {offset : Word}
    (above : (st.regs .sp).toNat ≤ offset.toNat) (bounded : offset.toNat+1 < 32768) :
    loadWord (internSave st) .ss offset = loadWord st .ss offset := by
  have point : (physical (st.segments .ss) offset).toNat = 31744+offset.toNat := by rw [ss,physical_boot_toNat]
  have next : (physical (st.segments .ss) offset+1).toNat = 31744+offset.toNat+1 := by
    rw [address_next_toNat (by rw [point]; omega),point]
  have first := intern_save_byte_frame ss lower upper (p := physical (st.segments .ss) offset)
    (Or.inr (by rw [point]; omega))
  have second := intern_save_byte_frame ss lower upper (p := physical (st.segments .ss) offset+1)
    (Or.inr (by rw [next]; omega))
  unfold loadWord read16
  rw [(intern_save_registers st).2.2.1,first,second]

/-- The consumed PUSH byte is taken from the pinned image. Actual heap/code
frames follow from the real stack layout; all admitted one-step paths agree. -/
theorem intern_save_execution {st : State} {heap : Heap} {next : Nat}
    (rep : MachineHeap st heap next) (loaded : RuntimeCodeLoaded st) (entry : st.ip = 189)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 514 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768) (world : BiosWorld) :
    ArchitectureCore.Steps 1 st (internSave st) ∧ BiosExecution 1 st (internSave st) world world [] ∧
      MachineHeap (internSave st) heap next ∧ RuntimeCodeLoaded (internSave st) ∧
      (internSave st).ip = 190 ∧ (∀ actual, ArchitectureCore.Steps 1 st actual → actual = internSave st) := by
  have layout : StackWordLayout st (st.regs .sp-2) := stack_decrement_layout cs ss 2 (by omega) upper
  have savedHeap := pairlis_push_heap rep layout (.reg .cx) 1
  have savedCode := push_runtime_loaded loaded layout (.reg .cx) 1
  have ip : (internSave st).ip = 190 := by change st.ip+1=190; rw [entry]; rfl
  have step : FullCore.step st = some (internSave st) := by
    apply FullCore.runtime_step_window (instruction := .core (.push (.reg .cx))) (length := 1)
      loaded 189 1 entry (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have full : FullCore.Steps 1 st (internSave st) := .succ step (.zero _)
  have cpu := RuntimeCore.base_steps_lift (LogicCore.base_steps_lift full)
  exact ⟨ArchitectureCore.base_steps_lift cpu,bios_execution_base_steps cpu world,savedHeap,savedCode,ip,
    fun actual observed => ArchitectureCore.full_trace_exact full observed⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.intern_save_registers
#print axioms SectorLisp.X86.intern_save_memory
#print axioms SectorLisp.X86.intern_save_word
#print axioms SectorLisp.X86.intern_save_byte_frame
#print axioms SectorLisp.X86.intern_save_caller_word
#print axioms SectorLisp.X86.intern_save_execution
