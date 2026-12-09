import SectorLisp.X86.AdmittedCarOriginalGoalsKernelCheck
import SectorLisp.AssemblyConcreteEval

namespace SectorLisp.X86.FirmwareAdmittedCarSemanticDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft FirmwareAdmittedCarForwardDraft

/-- SOURCE ONLY: the original finite semantic Apply derivation supplies the
CAR constructor arguments to the original pair of contextual goals.
This nonimport fragment awaits the actual parent module seal; no kernel claim. -/
theorem compatible_runtime_apply_car_derivation_original_goals
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {input output : AssemblyConcrete.RuntimeEvalState} {limit reserve symbol : Nat}
    {arguments environment result : Ptr} {events : List BiosEvent}
    (derivation : AssemblyConcrete.Apply readerContext printContext input (.atom symbol)
      arguments environment output result events)
    (kindCar : AssemblyLisp.builtinKind symbol = .car) :
    SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeApplyFirstReturnGoal
      Compatible Protected input output limit reserve (.atom symbol) arguments environment result events ∧
    SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeApplyObservedGoal
      Compatible Protected input output limit reserve (.atom symbol) arguments environment result events := by
  cases derivation with
  | resolve kind association recursive => cases (kindCar.symm.trans kind)
  | eq kind first second => cases (kindCar.symm.trans kind)
  | cons kind first second => cases (kindCar.symm.trans kind)
  | atom kind first => cases (kindCar.symm.trans kind)
  | car kind first field => exact compatible_runtime_car_original_goal_pair transport kind first field
  | cdr kind first field => cases (kindCar.symm.trans kind)
  | read kind fetched effect => cases (kindCar.symm.trans kind)
  | print kind fetched effect => cases (kindCar.symm.trans kind)

end SectorLisp.X86.FirmwareAdmittedCarSemanticDraft

#print axioms SectorLisp.X86.FirmwareAdmittedCarSemanticDraft.compatible_runtime_apply_car_derivation_original_goals
