import SectorLisp.X86.InternUntilHeads

namespace SectorLisp.X86
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- Even with modular SP, caller depth differs from the internal saved-word
slot. These guards use only the actual stack pointer, never a result oracle. -/
theorem intern_caller_same_stack_active {original st : State}
    (stack : st.regs .sp=original.regs .sp) : ¬internCallerBoundary original st := by
  intro stopped
  change st.regs .sp=original.regs .sp+2 at stopped
  rw [stack] at stopped
  change original.regs .sp=original.regs .sp+BitVec.ofNat 16 2 at stopped
  have number := congrArg BitVec.toNat stopped
  have bound := (original.regs .sp).isLt
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at number
  omega

theorem intern_caller_saved_stack_active {original st : State}
    (stack : st.regs .sp=original.regs .sp-2) : ¬internCallerBoundary original st := by
  intro stopped
  change st.regs .sp=original.regs .sp+2 at stopped
  rw [stack] at stopped
  change original.regs .sp-BitVec.ofNat 16 2=original.regs .sp+BitVec.ofNat 16 2 at stopped
  have number := congrArg BitVec.toNat stopped
  have bound := (original.regs .sp).isLt
  simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat] at number
  omega

theorem intern_saved_stack_pop (word : Word) : word-2+2=word := by
  apply BitVec.eq_of_toNat_eq
  have bound := word.isLt
  simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
  omega

/-- Nonemptiness follows from the operational boundary guard and actual
finite execution, rather than a separately chosen instruction budget. -/
theorem intern_caller_run_nonempty {count : Nat} {original st out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (active : ¬internCallerBoundary original st)
    (run : BiosExecutionUntil (internCallerBoundary original) count st out world after events) : count≠0 := by
  intro equal
  subst count
  have stopped := bios_until_stopped run
  have steps := bios_until_steps run
  cases steps
  exact active stopped

/-- At RET222 no positive-length assumption is needed: its actual stack
depth derives nonemptiness, and first-return inversion derives exactly one
instruction and the return word loaded from the caller's RAM. -/
theorem intern_caller_return_exact {count : Nat} {original st out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded st) (entry : st.ip=222)
    (stack : st.regs .sp=original.regs .sp)
    (run : BiosExecutionUntil (internCallerBoundary original) count st out world after events) :
    count=1 ∧ out=execute .ret 1 st ∧ world=after ∧ events=[] ∧
      out.ip=loadWord st .ss (st.regs .sp) ∧ out.regs .sp=original.regs .sp+2 :=
  intern_until_return code entry stack
    (intern_caller_run_nonempty (intern_caller_same_stack_active stack) run) run

end SectorLisp.X86
#print axioms SectorLisp.X86.intern_caller_same_stack_active
#print axioms SectorLisp.X86.intern_caller_saved_stack_active
#print axioms SectorLisp.X86.intern_saved_stack_pop
#print axioms SectorLisp.X86.intern_caller_run_nonempty
#print axioms SectorLisp.X86.intern_caller_return_exact
