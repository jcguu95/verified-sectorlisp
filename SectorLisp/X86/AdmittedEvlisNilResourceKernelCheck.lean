import SectorLisp.X86.AdmittedEvlisNilOriginalGoalsKernelCheck
import SectorLisp.X86.RuntimeResourceBudget

namespace SectorLisp.X86.FirmwareAdmittedNilResourceDraft

/- NONIMPORT SOURCE ONLY: requires the original RuntimeResourceBudget and
reviewed genuine NIL pair; parent seals and real imports remain owner duties. -/
theorem compatible_runtime_evlis_resource_nil_original_goals
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : SectorLisp.X86.FirmwareAdmittedTransportDraft.AdmittedCompatibleTransport Compatible Protected)
    {policy : AssemblyConcrete.StackPolicy} {input output : AssemblyConcrete.RuntimeEvalState}
    {limit reserve : Nat} {environment result : Ptr} {events : List BiosEvent}
    (budget : RuntimeEvlisResourceBudget policy limit input (.atom 0)
      environment output result events reserve) :
    SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeEvlisFirstReturnGoal
      Compatible Protected input output limit reserve (.atom 0) environment result events ∧
    SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeEvlisObservedGoal
      Compatible Protected input output limit reserve (.atom 0) environment result events := by
  cases budget with
  | nil st environment =>
    exact SectorLisp.X86.FirmwareAdmittedEvlisNilPairDraft.compatible_runtime_evlis_nil_original_goal_pair transport
  | cons notNil fetched headBudget tailBudget capacity => exact False.elim (notNil rfl)

end SectorLisp.X86.FirmwareAdmittedNilResourceDraft

#print axioms SectorLisp.X86.FirmwareAdmittedNilResourceDraft.compatible_runtime_evlis_resource_nil_original_goals
