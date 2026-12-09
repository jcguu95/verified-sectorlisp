import SectorLisp.X86.AdmittedEqOriginalGoalsKernelCheck
import SectorLisp.AssemblyConcreteEval

namespace SectorLisp.X86.FirmwareAdmittedEqSemanticDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft FirmwareAdmittedEqForwardDraft

/-- SOURCE ONLY: the original finite semantic Apply derivation supplies the
EQ constructor arguments to the already sealed pair of contextual goals. -/
theorem compatible_runtime_apply_eq_derivation_original_goals
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {input output : AssemblyConcrete.RuntimeEvalState} {limit reserve symbol : Nat}
    {arguments environment result : Ptr} {events : List BiosEvent}
    (derivation : AssemblyConcrete.Apply readerContext printContext input (.atom symbol)
      arguments environment output result events)
    (kindEq : AssemblyLisp.builtinKind symbol = .eq) :
    SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeApplyFirstReturnGoal
      Compatible Protected input output limit reserve (.atom symbol) arguments environment result events ∧
    SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeApplyObservedGoal
      Compatible Protected input output limit reserve (.atom symbol) arguments environment result events := by
  cases derivation with
  | resolve kind association recursive => cases (kindEq.symm.trans kind)
  | eq kind first second => exact compatible_runtime_eq_original_goal_pair transport kind first second
  | cons kind first second => cases (kindEq.symm.trans kind)
  | atom kind first => cases (kindEq.symm.trans kind)
  | car kind first field => cases (kindEq.symm.trans kind)
  | cdr kind first field => cases (kindEq.symm.trans kind)
  | read kind fetched effect => cases (kindEq.symm.trans kind)
  | print kind fetched effect => cases (kindEq.symm.trans kind)

end SectorLisp.X86.FirmwareAdmittedEqSemanticDraft

#print axioms SectorLisp.X86.FirmwareAdmittedEqSemanticDraft.compatible_runtime_apply_eq_derivation_original_goals
