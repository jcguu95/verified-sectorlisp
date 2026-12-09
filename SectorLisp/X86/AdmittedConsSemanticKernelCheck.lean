import SectorLisp.X86.AdmittedConsOriginalGoalsKernelCheck
import SectorLisp.AssemblyConcreteEval

namespace SectorLisp.X86.FirmwareAdmittedConsSemanticDraft

/- NONIMPORT SOURCE ONLY: requires the original semantic Apply definition and
FirmwareAdmittedConsForwardDraft's reviewed CONS101 pair. That pair's parents
still require owner validation; no future import or readiness is asserted. -/
theorem compatible_runtime_apply_cons_derivation_original_goals
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : SectorLisp.X86.FirmwareAdmittedTransportDraft.AdmittedCompatibleTransport Compatible Protected)
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {input output : AssemblyConcrete.RuntimeEvalState} {limit reserve symbol : Nat}
    {arguments environment result : Ptr} {events : List BiosEvent}
    (derivation : AssemblyConcrete.Apply readerContext printContext input (.atom symbol)
      arguments environment output result events)
    (kindCons : AssemblyLisp.builtinKind symbol = .cons)
    (capacity : input.eval.data.next+1 < 8192) :
    SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeApplyFirstReturnGoal
      Compatible Protected input output limit reserve (.atom symbol) arguments environment result events ∧
    SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeApplyObservedGoal
      Compatible Protected input output limit reserve (.atom symbol) arguments environment result events := by
  cases derivation with
  | resolve kind association recursive => cases (kindCons.symm.trans kind)
  | eq kind first second => cases (kindCons.symm.trans kind)
  | cons kind first second =>
    exact SectorLisp.X86.FirmwareAdmittedConsForwardDraft.compatible_runtime_cons_original_goal_pair
      readerContext printContext transport kind first second capacity
  | atom kind first => cases (kindCons.symm.trans kind)
  | car kind first field => cases (kindCons.symm.trans kind)
  | cdr kind first field => cases (kindCons.symm.trans kind)
  | read kind fetched effect => cases (kindCons.symm.trans kind)
  | print kind fetched effect => cases (kindCons.symm.trans kind)

end SectorLisp.X86.FirmwareAdmittedConsSemanticDraft

#print axioms SectorLisp.X86.FirmwareAdmittedConsSemanticDraft.compatible_runtime_apply_cons_derivation_original_goals
