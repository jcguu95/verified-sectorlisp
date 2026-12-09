import SectorLisp.X86.AdmittedEvalNilStepsKernelCheck

namespace SectorLisp.X86.FirmwareAdmittedNilSemanticDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft FirmwareAdmittedNilForwardDraft

/- NONIMPORT BODY: the genuine three-step NIL leaf must be independently
sealed before the owner selects its real module import. -/
theorem compatible_runtime_eval_nil_original_goal_pair
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {semantic : AssemblyConcrete.RuntimeEvalState} {limit reserve : Nat} {environment : Ptr} :
    SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeEvalFirstReturnGoal
      Compatible Protected semantic semantic limit reserve (.atom 0) environment (.atom 0) [] ∧
    SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeEvalObservedGoal
      Compatible Protected semantic semantic limit reserve (.atom 0) environment (.atom 0) [] := by
  constructor
  · intro before parent invariant initial
    have actual := eval_nil_three_admitted (Protected := Protected) parent
    obtain ⟨post,spare,eventSound,worldSound,cpu,bios⟩ :=
      runtime_eval_nil_observed_goal before parent invariant 3 (evalAtomNil false before)
        semantic.eval.world [] (admitted_until_erases actual)
    exact ⟨3,evalAtomNil false before,semantic.eval.world,[],actual,post,spare,eventSound,
      worldSound,cpu,bios,admitted_until_compatible_new transport actual initial⟩
  · intro before parent invariant initial count out next events run
    obtain ⟨post,spare,eventSound,worldSound,cpu,bios⟩ :=
      runtime_eval_nil_observed_goal before parent invariant count out next events (admitted_until_erases run)
    exact ⟨post,spare,eventSound,worldSound,cpu,bios,admitted_until_compatible_new transport run initial⟩

end SectorLisp.X86.FirmwareAdmittedNilSemanticDraft

#print axioms SectorLisp.X86.FirmwareAdmittedNilSemanticDraft.compatible_runtime_eval_nil_original_goal_pair
