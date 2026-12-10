import SectorLisp.X86.BiosExecutionUntil

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- Instruction inversion keeps the actual first-stop tail, rather than
extracting an unrelated raw path that could pass the procedure boundary. -/
theorem bios_until_cpu_head {halt : State → Prop} {count : Nat} {before out : State}
    {world after : BiosWorld} {events : List BiosEvent} {instruction : RuntimeCore.Instruction} {length : Nat}
    (recognized : RuntimeCore.decode (fetch before)=some (instruction,length))
    (nonempty : count≠0) (run : BiosExecutionUntil halt count before out world after events) :
    ∃ tailCount middle, count=tailCount+1 ∧ ¬halt before ∧ RuntimeCore.Step before middle ∧
      BiosExecutionUntil halt tailCount middle out world after events := by
  cases run with
  | done stopped => exact False.elim (nonempty rfl)
  | cpu active first tail => exact ⟨_,_,rfl,active,first,tail⟩
  | service active call tail =>
    cases call with
    | run decoded valid firmware returned service compatible =>
      have same := Option.some.inj ((ArchitectureCore.base_decode recognized).symm.trans decoded)
      cases same

/-- Actual INT inversion retains the same finite firmware call and its
first-stop interpreter tail. No firmware preservation or Lisp output is
inferred from the service relation; the independent ABI is still required. -/
theorem bios_until_interrupt_head {halt : State → Prop} {count : Nat} {before out : State}
    {world after : BiosWorld} {events : List BiosEvent} {vector : Byte}
    (decoded : ArchitectureCore.decode (fetch before)=some (.interrupt vector,2))
    (nonempty : count≠0) (run : BiosExecutionUntil halt count before out world after events) :
    ∃ callCount tailCount middle next event tailEvents,
      count=callCount+tailCount ∧ events=event::tailEvents ∧ ¬halt before ∧
      BiosMachineCall callCount before middle world next event ∧ 2≤callCount ∧
      BiosExecutionUntil halt tailCount middle out next after tailEvents := by
  cases run with
  | done stopped => exact False.elim (nonempty rfl)
  | cpu active first tail =>
    obtain ⟨auxiliary,transition⟩ := first
    cases recognized : RuntimeCore.decode (fetch before) with
    | none => simp [RuntimeCore.stepWithAuxiliary,recognized] at transition
    | some pair =>
      rcases pair with ⟨instruction,length⟩
      have same := Option.some.inj ((ArchitectureCore.base_decode recognized).symm.trans decoded)
      cases same
  | service active call tail => exact ⟨_,_,_,_,_,_,rfl,rfl,active,call,bios_machine_call_minimum call,tail⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.bios_until_cpu_head
#print axioms SectorLisp.X86.bios_until_interrupt_head
