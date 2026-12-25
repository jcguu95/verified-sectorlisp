import SectorLisp.X86.AssemblyRep
import SectorLisp.X86.PairlisFrames

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

private theorem evlis_tail_add_sub (word amount : Word) : word+amount-amount=word := by
  apply BitVec.eq_of_toNat_eq
  have bound := word.isLt
  have amountBound := amount.isLt
  simp only [BitVec.toNat_add,BitVec.toNat_sub]
  omega

private theorem evlis_tail_word_two : (2 : Word) = BitVec.ofNat 16 2 := by decide

/-- Actual head-return continuation: POP the previously saved tail, PUSH the
head result, then CALL Evlis. POP reads before either following store. -/
def evlisTailPrep1 (st : State) := execute (.pop .di) 1 st
def evlisTailPrep2 (st : State) := execute (.push (.reg .ax)) 1 (evlisTailPrep1 st)
def evlisTailPrep3 (st : State) := execute (.callRelative (BitVec.ofNat 16 65520)) 3 (evlisTailPrep2 st)

macro "evlis_tail_prep_simp" : tactic => `(tactic| simp [evlisTailPrep1,evlisTailPrep2,evlisTailPrep3,
  FullCore.execute,SectorLisp.X86.execute,lodswData,readOperand,writeOperand,effectiveOffset,
  setReg,setIp,storeWord,setMemory,evlis_tail_add_sub])

theorem evlis_tail_prep_frame (st : State) :
    (evlisTailPrep3 st).regs .sp = st.regs .sp-2 ∧
    (evlisTailPrep3 st).regs .di = loadWord st .ss (st.regs .sp) ∧
    (evlisTailPrep3 st).regs .dx = st.regs .dx ∧
    (evlisTailPrep3 st).regs .cx = st.regs .cx ∧
    (evlisTailPrep3 st).regs .bx = st.regs .bx ∧
    (evlisTailPrep3 st).regs .bp = st.regs .bp ∧
    (evlisTailPrep3 st).segments = st.segments ∧ (evlisTailPrep3 st).flags = st.flags := by
  evlis_tail_prep_simp

private theorem evlis_tail_heap_read_frame {before after : State} {heap : Heap} {next : Nat}
    (rep : MachineHeap before heap next) (memory : after.memory = before.memory)
    (segments : after.segments = before.segments) (cx : after.regs .cx = before.regs .cx) :
    MachineHeap after heap next := by
  refine ⟨(congrFun segments .ds).trans rep.ds,rep.capacity,cx.trans rep.frontier,rep.domain,rep.children,?_⟩
  intro address car cdr cell
  simpa [MachineCell,loadWord,memory,segments] using rep.encoded address car cdr cell

private theorem evlis_tail_prep_ips {st : State} (entry : st.ip = 234) :
    (evlisTailPrep1 st).ip = 235 ∧ (evlisTailPrep2 st).ip = 236 ∧ (evlisTailPrep3 st).ip = 223 := by
  evlis_tail_prep_simp
  rw [entry]
  decide

/-- All setup bytes are decoded from the fixed image. Source stack/code/heap
separation derives safety and representation after each store; the callee Evlis
result is not part of this setup theorem. -/
theorem evlis_tail_prep_execution {st : State} {heap : Heap} {next : Nat}
    (rep : MachineHeap st heap next) (loaded : RuntimeCodeLoaded st) (entry : st.ip = 234)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 514 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+3 < 32768) :
    FullCore.Steps 3 st (evlisTailPrep3 st) ∧ ArchitectureCore.Steps 3 st (evlisTailPrep3 st) ∧
    MachineHeap (evlisTailPrep3 st) heap next ∧ RuntimeCodeLoaded (evlisTailPrep3 st) ∧
    (evlisTailPrep3 st).ip = 223 ∧
    (∀ actual, ArchitectureCore.Steps 3 st actual → actual = evlisTailPrep3 st) := by
  have firstHeap : MachineHeap (evlisTailPrep1 st) heap next := evlis_tail_heap_read_frame rep rfl rfl rfl
  have firstCode : RuntimeCodeLoaded (evlisTailPrep1 st) := loaded
  have firstStack : (evlisTailPrep1 st).regs .sp = st.regs .sp+2 := by evlis_tail_prep_simp
  have pushLayout : StackWordLayout (evlisTailPrep1 st) ((evlisTailPrep1 st).regs .sp-2) := by
    refine ⟨cs,ss,?_,?_⟩
    · rw [firstStack,evlis_tail_add_sub]
      omega
    · rw [firstStack,evlis_tail_add_sub]
      omega
  have secondHeap := pairlis_push_heap firstHeap pushLayout (.reg .ax) 1
  have secondCode := push_runtime_loaded firstCode pushLayout (.reg .ax) 1
  have secondStack : (evlisTailPrep2 st).regs .sp = st.regs .sp := by evlis_tail_prep_simp
  have callLayout : StackWordLayout (evlisTailPrep2 st) ((evlisTailPrep2 st).regs .sp-2) :=
    stack_decrement_layout (st := evlisTailPrep2 st) cs ss 2 (by rw [secondStack]; omega) (by rw [secondStack]; omega)
  have finalHeap := pairlis_call_heap secondHeap callLayout (BitVec.ofNat 16 65520) 3
  have finalCode := call_runtime_loaded secondCode callLayout (BitVec.ofNat 16 65520) 3
  have ips := evlis_tail_prep_ips entry
  have first : FullCore.step st = some (evlisTailPrep1 st) := by
    apply FullCore.runtime_step_window (instruction := .core (.pop .di)) (length := 1) loaded 234 1 entry (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have second : FullCore.step (evlisTailPrep1 st) = some (evlisTailPrep2 st) := by
    apply FullCore.runtime_step_window (instruction := .core (.push (.reg .ax))) (length := 1) firstCode 235 1 ips.1 (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have third : FullCore.step (evlisTailPrep2 st) = some (evlisTailPrep3 st) := by
    apply FullCore.runtime_step_window (instruction := .core (.callRelative (BitVec.ofNat 16 65520))) (length := 3) secondCode 236 3 ips.2.1 (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have trace : FullCore.Steps 3 st (evlisTailPrep3 st) := .succ first (.succ second (.succ third (.zero _)))
  exact ⟨trace,ArchitectureCore.base_steps_lift (RuntimeCore.base_steps_lift (LogicCore.base_steps_lift trace)),
    finalHeap,finalCode,ips.2.2,fun actual observed => ArchitectureCore.full_trace_exact trace observed⟩

/-- The two exact stores are the saved head result and actual return IP239. -/
theorem evlis_tail_prep_memory {st : State} (entry : st.ip = 234) :
    (evlisTailPrep3 st).memory = write16 (write16 st.memory
      (physical (st.segments .ss) (st.regs .sp)) (st.regs .ax))
      (physical (st.segments .ss) (st.regs .sp-2)) 239 := by
  evlis_tail_prep_simp
  rw [entry]
  rfl

theorem evlis_tail_prep_byte_frame {st : State} (entry : st.ip = 234) (ss : st.segments .ss = 0x7c0)
    (lower : 514 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+3 < 32768)
    {address : Address} (outside : address.toNat < 31744+((st.regs .sp).toNat-2) ∨
      31744+(st.regs .sp).toNat+2 ≤ address.toNat) :
    (evlisTailPrep3 st).memory address = st.memory address := by
  have offset := word_decrement_toNat (st.regs .sp) 2 (by omega)
  rw [← evlis_tail_word_two] at offset
  have first : (physical (st.segments .ss) (st.regs .sp)).toNat = 31744+(st.regs .sp).toNat := by
    rw [ss,physical_boot_toNat]
  have second : (physical (st.segments .ss) (st.regs .sp-2)).toNat = 31744+((st.regs .sp).toNat-2) := by
    rw [ss,physical_boot_toNat,offset]
  rw [evlis_tail_prep_memory entry]
  rw [write16_interval_frame (address := physical (st.segments .ss) (st.regs .sp-2))
    (lower := 31744+((st.regs .sp).toNat-2)) (upper := 31744+(st.regs .sp).toNat+2)
    (by rw [second]; omega) (by rw [second]; omega) (by rw [second]; omega) outside]
  exact write16_interval_frame (address := physical (st.segments .ss) (st.regs .sp))
    (lower := 31744+((st.regs .sp).toNat-2)) (upper := 31744+(st.regs .sp).toNat+2)
    (by rw [first]; omega) (by rw [first]; omega) (by rw [first]; omega) outside

/-- The actual CALL pushes its next IP, which recursive Evlis's RET must read. -/
theorem evlis_tail_prep_return {st : State} (entry : st.ip = 234) :
    loadWord (evlisTailPrep3 st) .ss ((evlisTailPrep3 st).regs .sp) = 239 := by
  have callIp := (evlis_tail_prep_ips entry).2.1
  change read16 (write16 (evlisTailPrep2 st).memory
    (physical ((evlisTailPrep2 st).segments .ss) ((evlisTailPrep2 st).regs .sp-2))
    ((evlisTailPrep2 st).ip+3))
    (physical ((evlisTailPrep2 st).segments .ss) ((evlisTailPrep2 st).regs .sp-2)) = 239
  rw [write16_at,callIp]
  rfl

end SectorLisp.X86

#print axioms SectorLisp.X86.evlis_tail_prep_frame
#print axioms SectorLisp.X86.evlis_tail_prep_execution
#print axioms SectorLisp.X86.evlis_tail_prep_memory
#print axioms SectorLisp.X86.evlis_tail_prep_byte_frame
#print axioms SectorLisp.X86.evlis_tail_prep_return
