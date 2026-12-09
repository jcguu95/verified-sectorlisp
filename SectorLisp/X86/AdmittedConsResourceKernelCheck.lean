import SectorLisp.X86.AdmittedConsCapacityKernelCheck
import SectorLisp.X86.AdmittedConsSemanticKernelCheck

namespace SectorLisp.X86.FirmwareAdmittedApplyResourceKindDraft

/- NONIMPORT SOURCE ONLY: the actual capacity producer and original public
semantic erasure feed the CONS semantic pair. No capacity premise is added
to this resource bridge; all indices and reserve remain those of budget. -/
theorem compatible_runtime_apply_resource_cons_original_goals
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : SectorLisp.X86.FirmwareAdmittedTransportDraft.AdmittedCompatibleTransport Compatible Protected)
    {policy : AssemblyConcrete.StackPolicy} {input output : AssemblyConcrete.RuntimeEvalState}
    {limit reserve symbol : Nat} {arguments environment result : Ptr} {events : List BiosEvent}
    (budget : RuntimeApplyResourceBudget policy limit input (.atom symbol)
      arguments environment output result events reserve)
    (kindCons : AssemblyLisp.builtinKind symbol = .cons) :
    SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeApplyFirstReturnGoal
      Compatible Protected input output limit reserve (.atom symbol) arguments environment result events ∧
    SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeApplyObservedGoal
      Compatible Protected input output limit reserve (.atom symbol) arguments environment result events := by
  have capacity := SectorLisp.X86.FirmwareAdmittedConsCapacityDraft.runtime_apply_resource_cons_capacity
    budget kindCons
  have derivation := SectorLisp.X86.runtime_apply_resource_budget_semantics budget
  exact SectorLisp.X86.FirmwareAdmittedConsSemanticDraft.compatible_runtime_apply_cons_derivation_original_goals
    transport derivation kindCons capacity

end SectorLisp.X86.FirmwareAdmittedApplyResourceKindDraft

#print axioms SectorLisp.X86.FirmwareAdmittedApplyResourceKindDraft.compatible_runtime_apply_resource_cons_original_goals
