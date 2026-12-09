import SectorLisp.X86.AdmittedPureOriginalGoalsKernelCheck
import SectorLisp.X86.AdmittedConsCapacityKernelCheck

namespace SectorLisp.X86.FirmwareAdmittedPureResourceDraft

/- NONIMPORT SOURCE ONLY: original resource budget derives conditional CONS
capacity and finite Apply semantics, then invokes the genuine five-pair
provider. CAR/CONS parent validation and real imports remain owner duties. -/
theorem compatible_runtime_apply_pure_resource_original_goal_pair
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : SectorLisp.X86.FirmwareAdmittedTransportDraft.AdmittedCompatibleTransport Compatible Protected)
    {policy : AssemblyConcrete.StackPolicy} {input output : AssemblyConcrete.RuntimeEvalState}
    {limit reserve symbol : Nat} {arguments environment result : Ptr} {events : List BiosEvent}
    (budget : RuntimeApplyResourceBudget policy limit input (.atom symbol)
      arguments environment output result events reserve)
    (notResolve : AssemblyLisp.builtinKind symbol ≠ .resolve)
    (notRead : AssemblyLisp.builtinKind symbol ≠ .read)
    (notPrint : AssemblyLisp.builtinKind symbol ≠ .print) :
    SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeApplyFirstReturnGoal
      Compatible Protected input output limit reserve (.atom symbol) arguments environment result events ∧
    SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeApplyObservedGoal
      Compatible Protected input output limit reserve (.atom symbol) arguments environment result events := by
  have allocation : AssemblyLisp.builtinKind symbol = .cons → input.eval.data.next+1 < 8192 := by
    intro kindCons
    exact SectorLisp.X86.FirmwareAdmittedConsCapacityDraft.runtime_apply_resource_cons_capacity budget kindCons
  have derivation := SectorLisp.X86.runtime_apply_resource_budget_semantics budget
  exact SectorLisp.X86.FirmwareAdmittedPureForwardDraft.compatible_runtime_apply_pure_derivation_original_goal_pair
    transport derivation notResolve notRead notPrint allocation

end SectorLisp.X86.FirmwareAdmittedPureResourceDraft

#print axioms SectorLisp.X86.FirmwareAdmittedPureResourceDraft.compatible_runtime_apply_pure_resource_original_goal_pair
