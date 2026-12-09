import SectorLisp.X86.AdmittedCarPrefixKernelCheck
import SectorLisp.X86.AdmittedCarTailKernelCheck

namespace SectorLisp.X86.FirmwareAdmittedCarForwardDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedCarPrefixDraft FirmwareAdmittedCarTailDraft

/- NONIMPORT BODY: append the source-reviewed CAR12 and CAR2 components and use
original RuntimeCar public providers. No future import or new goal definition. -/
theorem compatible_runtime_car_first_return_goal
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {semantic : AssemblyConcrete.RuntimeEvalState} {limit reserve symbol : Nat}
    {arguments first rest value other environment : Ptr}
    (kind : AssemblyLisp.builtinKind symbol = .car)
    (cell : AssemblyLisp.fetch semantic.eval arguments = some (first,rest))
    (firstCell : AssemblyLisp.fetch semantic.eval first = some (value,other)) :
    SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeApplyFirstReturnGoal
      Compatible Protected semantic semantic limit reserve (.atom symbol) arguments environment value [] := by
  have tag := (pure_builtin_singleton_tags symbol).2 kind
  subst symbol
  intro before parent invariant initial
  obtain ⟨actualPrefix,code,entry,stack⟩ := car_prefix12_admitted (Protected := Protected)
    parent.functionWord kind parent.code parent.entry semantic.eval.world
  have upper : ((carBranch6 (builtinHeader4 (applyDispatch false before))).regs .sp).toNat+1<32768 := by
    simpa only [stack] using parent.room.upper
  have last := car_tail_admitted_first_return (Protected := Protected) code entry upper semantic.eval.world
  have lastAtParent : AdmittedBiosUntil Protected
      (fun out => (before.regs .sp).toNat < (out.regs .sp).toNat) 2
      (carBranch6 (builtinHeader4 (applyDispatch false before)))
      (applyCarRun false before) semantic.eval.world semantic.eval.world [] := by
    simpa only [applyCarRun,carBuiltinTailRun,stack] using last
  have actual : AdmittedBiosUntil Protected
      (fun out => (before.regs .sp).toNat < (out.regs .sp).toNat) 14
      before (applyCarRun false before) semantic.eval.world semantic.eval.world [] := by
    simpa only [List.append_nil] using actualPrefix.append_until lastAtParent
  obtain ⟨post,spare,eventSound,worldSound,cpu,bios⟩ :=
    SectorLisp.X86.runtime_apply_car_observed_goal cell firstCell
      before parent invariant 14 (applyCarRun false before) semantic.eval.world []
      (ContextualFirmwareDesignDraft.admitted_until_erases actual)
  have finalCompatible := admitted_until_compatible_new transport actual initial
  exact ⟨14,applyCarRun false before,semantic.eval.world,[],actual,post,spare,
    eventSound,worldSound,cpu,bios,finalCompatible⟩

/-- Original universal CAR half retains every admitted actual auxiliary choice. -/
theorem compatible_runtime_car_original_goal_pair
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {semantic : AssemblyConcrete.RuntimeEvalState} {limit reserve symbol : Nat}
    {arguments first rest value other environment : Ptr}
    (kind : AssemblyLisp.builtinKind symbol = .car)
    (cell : AssemblyLisp.fetch semantic.eval arguments = some (first,rest))
    (firstCell : AssemblyLisp.fetch semantic.eval first = some (value,other)) :
    SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeApplyFirstReturnGoal
      Compatible Protected semantic semantic limit reserve (.atom symbol) arguments environment value [] ∧
    SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeApplyObservedGoal
      Compatible Protected semantic semantic limit reserve (.atom symbol) arguments environment value [] := by
  refine ⟨compatible_runtime_car_first_return_goal transport kind cell firstCell,?_⟩
  intro before parent invariant initial count actual next actualEvents run
  obtain ⟨post,spare,eventSound,worldSound,cpu,bios⟩ :=
    SectorLisp.X86.runtime_apply_car_kind_observed_goal kind cell firstCell
      before parent invariant count actual next actualEvents
      (ContextualFirmwareDesignDraft.admitted_until_erases run)
  exact ⟨post,spare,eventSound,worldSound,cpu,bios,
    admitted_until_compatible_new transport run initial⟩

end SectorLisp.X86.FirmwareAdmittedCarForwardDraft

#print axioms SectorLisp.X86.FirmwareAdmittedCarForwardDraft.compatible_runtime_car_first_return_goal
#print axioms SectorLisp.X86.FirmwareAdmittedCarForwardDraft.compatible_runtime_car_original_goal_pair
