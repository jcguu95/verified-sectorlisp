import SectorLisp.X86.AdmittedQuoteOriginalGoalsKernelCheck

namespace SectorLisp.X86.FirmwareAdmittedQuoteResourceDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Exact original quoted constructor. -/
theorem compatible_runtime_eval_resource_quoted_original_goals
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {semantic : AssemblyConcrete.RuntimeEvalState} {limit address : Nat}
    {arguments value rest environment : Ptr}
    (cell : AssemblyLisp.fetch semantic.eval (.cell address)=some (.atom 12,arguments))
    (argumentCell : AssemblyLisp.fetch semantic.eval arguments=some (value,rest)) :
    AdmittedRuntimeEvalFirstReturnGoal Compatible Protected semantic semantic limit 16
      (.cell address) environment value [] ∧
    AdmittedRuntimeEvalObservedGoal Compatible Protected semantic semantic limit 16
      (.cell address) environment value [] := by
  exact ⟨FirmwareAdmittedRuntimeQuoteGoalDraft.admitted_runtime_eval_quote_first_return_goal
      transport cell argumentCell,
    FirmwareAdmittedRuntimeQuoteGoalDraft.admitted_runtime_eval_quote_observed_goal
      transport cell argumentCell⟩

end SectorLisp.X86.FirmwareAdmittedQuoteResourceDraft

#print axioms SectorLisp.X86.FirmwareAdmittedQuoteResourceDraft.compatible_runtime_eval_resource_quoted_original_goals
