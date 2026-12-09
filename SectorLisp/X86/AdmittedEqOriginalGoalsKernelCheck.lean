import SectorLisp.X86.AdmittedEqPrefixKernelCheck

namespace SectorLisp.X86.FirmwareAdmittedEqForwardDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft

theorem eq_until_prefix {Protected : Address → Prop} {halt : State → Prop}
    {n : Nat} {before out : State} {world after : BiosWorld} {events : List BiosEvent}
    (run : AdmittedBiosUntil Protected halt n before out world after events) :
    AdmittedBiosPrefix Protected halt n before out world after events := by
  induction run with
  | done stopped => exact .zero _ _
  | cpu active step frame tail ih => exact .cpu active step frame ih
  | service active call tail ih => exact .service active call ih

/-- The original fully qualified contextual EQ existence goal. All twenty-one
    CPU edges are constructed; erasure is used only afterwards for the full post. -/
theorem compatible_runtime_eq_first_return_goal
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {semantic : AssemblyConcrete.RuntimeEvalState} {limit reserve symbol : Nat}
    {arguments p tail q rest environment : Ptr}
    (kind : AssemblyLisp.builtinKind symbol=.eq)
    (first : AssemblyLisp.fetch semantic.eval arguments=some (p,tail))
    (second : AssemblyLisp.fetch semantic.eval tail=some (q,rest)) :
    SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeApplyFirstReturnGoal
      Compatible Protected semantic semantic limit reserve (.atom symbol) arguments environment
      (AssemblyLisp.eqResult p q) [] := by
  intro before parent invariant initial
  obtain ⟨actualPrefix,code,entry,stack⟩ :=
    eq_prefix17_admitted (Protected := Protected) parent.functionWord kind parent.code parent.entry semantic.eval.world
  have upper : ((binaryBuiltinEntryRun (builtinHeader4 (applyDispatch false before))).regs .sp).toNat+1<32768 := by
    simpa only [stack] using parent.room.upper
  have last := eq_tail_admitted_first_return (Protected := Protected) code entry upper semantic.eval.world
  have lastAtParent : AdmittedBiosUntil Protected
      (fun out => (before.regs .sp).toNat<(out.regs .sp).toNat) 4
      (binaryBuiltinEntryRun (builtinHeader4 (applyDispatch false before)))
      (applyEqRun false false false before) semantic.eval.world semantic.eval.world [] := by
    simpa only [stack,applyEqRun,eqBuiltinTailRun] using last
  have actual : AdmittedBiosUntil Protected
      (fun out => (before.regs .sp).toNat<(out.regs .sp).toNat) 21
      before (applyEqRun false false false before) semantic.eval.world semantic.eval.world [] := by
    simpa only [List.append_nil] using actualPrefix.append_until lastAtParent
  obtain ⟨post,spare,eventSound,worldSound,cpu,bios⟩ := runtime_apply_eq_observed_goal kind first second
    before parent invariant 21 (applyEqRun false false false before) semantic.eval.world []
    (admitted_until_erases actual)
  have finalCompatible := admitted_until_compatible_new transport actual initial
  exact ⟨21,applyEqRun false false false before,semantic.eval.world,[],actual,post,spare,
    eventSound,worldSound,cpu,bios,finalCompatible⟩

/-- The universal half keeps arbitrary actual AF choices in the SAME input run. -/
theorem compatible_runtime_eq_original_goal_pair
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {semantic : AssemblyConcrete.RuntimeEvalState} {limit reserve symbol : Nat}
    {arguments p tail q rest environment : Ptr}
    (kind : AssemblyLisp.builtinKind symbol=.eq)
    (first : AssemblyLisp.fetch semantic.eval arguments=some (p,tail))
    (second : AssemblyLisp.fetch semantic.eval tail=some (q,rest)) :
    SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeApplyFirstReturnGoal
      Compatible Protected semantic semantic limit reserve (.atom symbol) arguments environment
      (AssemblyLisp.eqResult p q) [] ∧
    SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeApplyObservedGoal
      Compatible Protected semantic semantic limit reserve (.atom symbol) arguments environment
      (AssemblyLisp.eqResult p q) [] := by
  refine ⟨compatible_runtime_eq_first_return_goal transport kind first second,?_⟩
  intro before parent invariant initial count out after events run
  obtain ⟨post,spare,eventSound,worldSound,cpu,bios⟩ := runtime_apply_eq_observed_goal kind first second
    before parent invariant count out after events (admitted_until_erases run)
  exact ⟨post,spare,eventSound,worldSound,cpu,bios,admitted_until_compatible_new transport run initial⟩

end SectorLisp.X86.FirmwareAdmittedEqForwardDraft

#print axioms SectorLisp.X86.FirmwareAdmittedEqForwardDraft.eq_until_prefix
#print axioms SectorLisp.X86.FirmwareAdmittedEqForwardDraft.compatible_runtime_eq_first_return_goal
#print axioms SectorLisp.X86.FirmwareAdmittedEqForwardDraft.compatible_runtime_eq_original_goal_pair
