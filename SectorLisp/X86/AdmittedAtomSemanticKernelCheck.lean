import SectorLisp.X86.AdmittedAtomOriginalGoalsKernelCheck
import SectorLisp.AssemblyConcreteEval

namespace SectorLisp.X86.FirmwareAdmittedAtomSemanticDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft FirmwareAdmittedAtomForwardDraft

/-- SOURCE ONLY: the original finite semantic Apply derivation supplies the
ATOM constructor arguments to the already sealed pair of contextual goals. -/
theorem compatible_runtime_apply_atom_derivation_original_goals
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {input output : AssemblyConcrete.RuntimeEvalState} {limit reserve symbol : Nat}
    {arguments environment result : Ptr} {events : List BiosEvent}
    (derivation : AssemblyConcrete.Apply readerContext printContext input (.atom symbol)
      arguments environment output result events)
    (kindAtom : AssemblyLisp.builtinKind symbol = .atom) :
    SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeApplyFirstReturnGoal
      Compatible Protected input output limit reserve (.atom symbol) arguments environment result events ∧
    SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeApplyObservedGoal
      Compatible Protected input output limit reserve (.atom symbol) arguments environment result events := by
  cases derivation with
  | resolve kind association recursive => cases (kindAtom.symm.trans kind)
  | eq kind first second => cases (kindAtom.symm.trans kind)
  | cons kind first second => cases (kindAtom.symm.trans kind)
  | atom kind first => exact compatible_runtime_atom_original_goal_pair transport kind first
  | car kind first field => cases (kindAtom.symm.trans kind)
  | cdr kind first field => cases (kindAtom.symm.trans kind)
  | read kind fetched effect => cases (kindAtom.symm.trans kind)
  | print kind fetched effect => cases (kindAtom.symm.trans kind)

end SectorLisp.X86.FirmwareAdmittedAtomSemanticDraft

#print axioms SectorLisp.X86.FirmwareAdmittedAtomSemanticDraft.compatible_runtime_apply_atom_derivation_original_goals
