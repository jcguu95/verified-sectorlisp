import SectorLisp.X86.PairlisFrames

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- Actual named-function resolver entry: PUSH SI329 and CALL Assoc330.
The displacement41 is taken from the pinned image and reaches Assoc374. -/
def resolveSave (st : State) := execute (.push (.reg .si)) 1 st
def resolveCall (st : State) := execute (.callRelative (BitVec.ofNat 16 41)) 3 (resolveSave st)

private theorem resolve_decrement (word : Word) (lower : 2 ≤ word.toNat) :
    (word-2).toNat = word.toNat-2 := word_decrement_toNat word 2 lower

private theorem resolve_offsets {st : State} (lower : 4 ≤ (st.regs .sp).toNat) :
    (st.regs .sp-2).toNat = (st.regs .sp).toNat-2 ∧
    (st.regs .sp-2-2).toNat = (st.regs .sp).toNat-4 := by
  have first := resolve_decrement (st.regs .sp) (by omega)
  have second := resolve_decrement (st.regs .sp-2) (by rw [first]; omega)
  exact ⟨first,by rw [second,first]; omega⟩

theorem resolve_call_registers (st : State) :
    (resolveCall st).regs .sp = st.regs .sp-2-2 ∧
    (∀ reg, reg ≠ .sp → (resolveCall st).regs reg = st.regs reg) ∧
    (resolveCall st).segments = st.segments ∧ (resolveCall st).flags = st.flags := by
  refine ⟨rfl,?_,rfl,rfl⟩
  intro reg notSp
  simp [resolveCall,resolveSave,SectorLisp.X86.execute,setReg,setIp,storeWord,setMemory,notSp]

theorem resolve_call_memory {st : State} (entry : st.ip = 329) :
    (resolveCall st).memory =
      write16 (write16 st.memory (physical (st.segments .ss) (st.regs .sp-2)) (st.regs .si))
        (physical (st.segments .ss) (st.regs .sp-2-2)) 333 := by
  simp only [resolveCall,resolveSave,SectorLisp.X86.execute,readOperand,setReg,setIp,storeWord,setMemory]
  rw [entry]
  rfl

/-- Actual stores derive heap/code preservation and the true Assoc entry.
All admitted architectural prefixes execute these same two instructions. -/
theorem resolve_call_execution {st : State} {heap : Heap} {next : Nat}
    (rep : MachineHeap st heap next) (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 329) (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 516 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768) :
    FullCore.Steps 2 st (resolveCall st) ∧ ArchitectureCore.Steps 2 st (resolveCall st) ∧
      MachineHeap (resolveCall st) heap next ∧ RuntimeCodeLoaded (resolveCall st) ∧
      (resolveCall st).ip = 374 ∧
      (∀ actual, ArchitectureCore.Steps 2 st actual → actual = resolveCall st) := by
  have saveLayout : StackWordLayout st (st.regs .sp-2) :=
    stack_decrement_layout cs ss 2 (by omega) upper
  have savedHeap := pairlis_push_heap rep saveLayout (.reg .si) 1
  have savedCode := push_runtime_loaded loaded saveLayout (.reg .si) 1
  have savedSp : (resolveSave st).regs .sp = st.regs .sp-2 := rfl
  have savedCs : (resolveSave st).segments .cs = 0x7c0 := cs
  have savedSs : (resolveSave st).segments .ss = 0x7c0 := ss
  have savedNat := resolve_decrement (st.regs .sp) (by omega)
  have callLayout : StackWordLayout (resolveSave st) ((resolveSave st).regs .sp-2) :=
    stack_decrement_layout savedCs savedSs 2
      (by rw [savedSp,savedNat]; omega) (by rw [savedSp,savedNat]; omega)
  have calledHeap := pairlis_call_heap savedHeap callLayout (BitVec.ofNat 16 41) 3
  have calledCode := call_runtime_loaded savedCode callLayout (BitVec.ofNat 16 41) 3
  have savedIp : (resolveSave st).ip = 330 := by change st.ip+1=330; rw [entry]; rfl
  have calledIp : (resolveCall st).ip = 374 := by
    change (resolveSave st).ip+3+BitVec.ofNat 16 41=374
    rw [savedIp]
    rfl
  have saveStep : FullCore.step st = some (resolveSave st) := by
    apply FullCore.runtime_step_window (instruction := .core (.push (.reg .si)))
      (length := 1) loaded 329 1 entry (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have callStep : FullCore.step (resolveSave st) = some (resolveCall st) := by
    apply FullCore.runtime_step_window (instruction := .core (.callRelative (BitVec.ofNat 16 41)))
      (length := 3) savedCode 330 3 savedIp (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have full : FullCore.Steps 2 st (resolveCall st) := .succ saveStep (.succ callStep (.zero _))
  exact ⟨full,ArchitectureCore.base_steps_lift (RuntimeCore.base_steps_lift (LogicCore.base_steps_lift full)),
    calledHeap,calledCode,calledIp,fun actual observed => ArchitectureCore.full_trace_exact full observed⟩

/-- Both actual words lie strictly below the original caller. This byte frame
also protects lower symbols and the upper heap under the explicit stack budget. -/
theorem resolve_call_byte_frame {st : State} (entry : st.ip = 329)
    (ss : st.segments .ss = 0x7c0) (lower : 516 ≤ (st.regs .sp).toNat)
    (upper : (st.regs .sp).toNat+1 < 32768) {p : Address}
    (outside : p.toNat < 31744+((st.regs .sp).toNat-4) ∨ 31744+(st.regs .sp).toNat ≤ p.toNat) :
    (resolveCall st).memory p = st.memory p := by
  have offsets := resolve_offsets (st := st) (by omega)
  have first : (physical (st.segments .ss) (st.regs .sp-2)).toNat = 31744+((st.regs .sp).toNat-2) := by
    rw [ss,physical_boot_toNat,offsets.1]
  have second : (physical (st.segments .ss) (st.regs .sp-2-2)).toNat = 31744+((st.regs .sp).toNat-4) := by
    rw [ss,physical_boot_toNat,offsets.2]
  rw [resolve_call_memory entry]
  rw [write16_interval_frame (address := physical (st.segments .ss) (st.regs .sp-2-2))
    (lower := 31744+((st.regs .sp).toNat-4)) (upper := 31744+(st.regs .sp).toNat)
    (by rw [second]; omega) (by rw [second]; omega) (by rw [second]; omega) outside]
  exact write16_interval_frame (address := physical (st.segments .ss) (st.regs .sp-2))
    (lower := 31744+((st.regs .sp).toNat-4)) (upper := 31744+(st.regs .sp).toNat)
    (by rw [first]; omega) (by rw [first]; omega) (by rw [first]; omega) outside

/-- The original argument pointer survives the later real CALL store in the
next lower slot. This is the word POP SI333 will actually restore. -/
theorem resolve_call_saved_arguments {st : State} (entry : st.ip = 329)
    (ss : st.segments .ss = 0x7c0) (lower : 516 ≤ (st.regs .sp).toNat)
    (upper : (st.regs .sp).toNat+1 < 32768) :
    loadWord (resolveCall st) .ss (st.regs .sp-2) = st.regs .si := by
  have offsets := resolve_offsets (st := st) (by omega)
  have first : (physical (st.segments .ss) (st.regs .sp-2)).toNat = 31744+((st.regs .sp).toNat-2) := by
    rw [ss,physical_boot_toNat,offsets.1]
  have second : (physical (st.segments .ss) (st.regs .sp-2-2)).toNat = 31744+((st.regs .sp).toNat-4) := by
    rw [ss,physical_boot_toNat,offsets.2]
  have apart : WordApart (physical (st.segments .ss) (st.regs .sp-2))
      (physical (st.segments .ss) (st.regs .sp-2-2)) :=
    wordApart_symm (wordApart_of_lt (by rw [second]; omega) (by rw [first]; omega) (by rw [first,second]; omega))
  unfold loadWord
  rw [(resolve_call_registers st).2.2.1,resolve_call_memory entry]
  rw [read16_frame apart.1 apart.2.1 apart.2.2.1 apart.2.2.2,write16_at]

theorem resolve_call_return_word {st : State} (entry : st.ip = 329) :
    loadWord (resolveCall st) .ss ((resolveCall st).regs .sp) = 333 := by
  unfold loadWord
  rw [(resolve_call_registers st).1,(resolve_call_registers st).2.2.1,resolve_call_memory entry]
  exact write16_at _ _ _

end SectorLisp.X86

#print axioms SectorLisp.X86.resolve_call_execution
#print axioms SectorLisp.X86.resolve_call_byte_frame
#print axioms SectorLisp.X86.resolve_call_saved_arguments
#print axioms SectorLisp.X86.resolve_call_return_word
#print axioms SectorLisp.X86.resolve_call_registers
#print axioms SectorLisp.X86.resolve_call_memory
