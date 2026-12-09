import SectorLisp.X86.AdmittedEqOriginalGoalsKernelCheck
import SectorLisp.X86.AdmittedAtomOriginalGoalsKernelCheck
import SectorLisp.X86.AdmittedCarOriginalGoalsKernelCheck
import SectorLisp.X86.AdmittedCdrOriginalGoalsKernelCheck
import SectorLisp.X86.AdmittedConsOriginalGoalsKernelCheck
import SectorLisp.AssemblyConcreteEval

namespace SectorLisp.X86.FirmwareAdmittedPureForwardDraft

/- NONIMPORT component: five genuine admitted pairs are host dependencies.
CAR and CONS parents remain source-only; no kernel or mutual closure claim. -/
theorem compatible_runtime_apply_pure_derivation_original_goal_pair
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : SectorLisp.X86.FirmwareAdmittedTransportDraft.AdmittedCompatibleTransport Compatible Protected)
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {input output : AssemblyConcrete.RuntimeEvalState} {limit reserve symbol : Nat}
    {arguments environment result : Ptr} {events : List BiosEvent}
    (derivation : AssemblyConcrete.Apply readerContext printContext input (.atom symbol) arguments environment output result events)
    (notResolve : AssemblyLisp.builtinKind symbol≠.resolve)
    (notRead : AssemblyLisp.builtinKind symbol≠.read)
    (notPrint : AssemblyLisp.builtinKind symbol≠.print)
    (allocation : AssemblyLisp.builtinKind symbol=.cons → input.eval.data.next+1<8192) :
    SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeApplyFirstReturnGoal Compatible Protected input output limit reserve (.atom symbol) arguments environment result events ∧
      SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeApplyObservedGoal Compatible Protected input output limit reserve (.atom symbol) arguments environment result events := by
  cases derivation with
  | resolve kind association recursive => exact False.elim (notResolve kind)
  | eq kind first second => exact SectorLisp.X86.FirmwareAdmittedEqForwardDraft.compatible_runtime_eq_original_goal_pair transport kind first second
  | cons kind first second =>
    exact SectorLisp.X86.FirmwareAdmittedConsForwardDraft.compatible_runtime_cons_original_goal_pair readerContext printContext transport kind first second (allocation kind)
  | atom kind first => exact SectorLisp.X86.FirmwareAdmittedAtomForwardDraft.compatible_runtime_atom_original_goal_pair transport kind first
  | car kind first field => exact SectorLisp.X86.FirmwareAdmittedCarForwardDraft.compatible_runtime_car_original_goal_pair transport kind first field
  | cdr kind first field => exact SectorLisp.X86.FirmwareAdmittedCdrForwardDraft.compatible_runtime_cdr_original_goal_pair transport kind first field
  | read kind fetched effect => exact False.elim (notRead kind)
  | print kind fetched effect => exact False.elim (notPrint kind)


end SectorLisp.X86.FirmwareAdmittedPureForwardDraft

#print axioms SectorLisp.X86.FirmwareAdmittedPureForwardDraft.compatible_runtime_apply_pure_derivation_original_goal_pair
