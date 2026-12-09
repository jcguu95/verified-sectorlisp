import SectorLisp.X86.AdmittedTraceCutKernelCheck

namespace SectorLisp.X86.FirmwareAdmittedCutDraft

open ContextualFirmwareDesignDraft

/- SOURCE_ONLY / UNCOMPILED. Original admitted child first return is reused
as a nonstopping parent prefix. Only guards weaken; the actual CPU/service
steps, frames, worlds and events remain unchanged. No raw trace is lifted. -/
theorem admitted_child_until_parent_prefix {Protected : Address → Prop}
    {parentHalt childHalt : State → Prop} {count : Nat} {before out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (included : ∀ state, parentHalt state → childHalt state)
    (run : AdmittedBiosUntil Protected childHalt count before out world after events) :
    AdmittedBiosPrefix Protected parentHalt count before out world after events := by
  induction run with
  | done stopped => exact .zero _ _
  | cpu active step frame tail ih =>
    exact .cpu (fun hit => active (included _ hit)) step frame ih
  | service active call tail ih =>
    exact .service (fun hit => active (included _ hit)) call ih


end SectorLisp.X86.FirmwareAdmittedCutDraft

#print axioms SectorLisp.X86.FirmwareAdmittedCutDraft.admitted_child_until_parent_prefix
