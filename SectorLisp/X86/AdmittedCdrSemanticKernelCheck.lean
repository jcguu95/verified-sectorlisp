import SectorLisp.X86.AdmittedCdrOriginalGoalsKernelCheck
import SectorLisp.AssemblyConcreteEval

namespace SectorLisp.X86.FirmwareAdmittedCdrSemanticDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft FirmwareAdmittedCdrForwardDraft

/-- SOURCE ONLY: the original finite semantic Apply derivation supplies the
CDR constructor arguments to the original pair of contextual goals.
This nonimport fragment awaits the actual parent module seal; no kernel claim. -/
theorem compatible_runtime_apply_cdr_derivation_original_goals
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {input output : AssemblyConcrete.RuntimeEvalState} {limit reserve symbol : Nat}
    {arguments environment result : Ptr} {events : List BiosEvent}
    (derivation : AssemblyConcrete.Apply readerContext printContext input (.atom symbol)
      arguments environment output result events)
    (kindCdr : AssemblyLisp.builtinKind symbol = .cdr) :
    SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeApplyFirstReturnGoal
      Compatible Protected input output limit reserve (.atom symbol) arguments environment result events ∧
    SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeApplyObservedGoal
      Compatible Protected input output limit reserve (.atom symbol) arguments environment result events := by
  cases derivation with
  | resolve kind association recursive => cases (kindCdr.symm.trans kind)
  | eq kind first second => cases (kindCdr.symm.trans kind)
  | cons kind first second => cases (kindCdr.symm.trans kind)
  | atom kind first => cases (kindCdr.symm.trans kind)
  | car kind first field => cases (kindCdr.symm.trans kind)
  | cdr kind first field => exact compatible_runtime_cdr_original_goal_pair transport kind first field
  | read kind fetched effect => cases (kindCdr.symm.trans kind)
  | print kind fetched effect => cases (kindCdr.symm.trans kind)

end SectorLisp.X86.FirmwareAdmittedCdrSemanticDraft

#print axioms SectorLisp.X86.FirmwareAdmittedCdrSemanticDraft.compatible_runtime_apply_cdr_derivation_original_goals
