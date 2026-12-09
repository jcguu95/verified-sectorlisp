import SectorLisp.X86.AdmittedTraceCutKernelCheck

namespace SectorLisp.X86.FirmwareAdmittedActualHaltDraft

open ContextualFirmwareDesignDraft

/-- An already halted actual admitted suffix is its zero-step constructor.
The active guard excludes CPU/service constructors at that SAME state. -/
theorem admitted_until_at_actual_halt {Protected : Address → Prop} {halt : State → Prop}
    {count : Nat} {before out : State} {world after : BiosWorld} {events : List BiosEvent}
    (stopped : halt before) (run : AdmittedBiosUntil Protected halt count before out world after events) :
    count=0 ∧ out=before ∧ after=world ∧ events=[] := by
  cases run with
  | done endpoint => exact ⟨rfl,rfl,rfl,rfl⟩
  | cpu active step frame tail => exact False.elim (active stopped)
  | service active call tail => exact False.elim (active stopped)

end SectorLisp.X86.FirmwareAdmittedActualHaltDraft

#print axioms SectorLisp.X86.FirmwareAdmittedActualHaltDraft.admitted_until_at_actual_halt
