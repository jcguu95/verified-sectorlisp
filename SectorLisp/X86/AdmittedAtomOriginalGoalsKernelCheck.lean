import SectorLisp.X86.AdmittedAtomPrefixKernelCheck
import SectorLisp.X86.AdmittedAtomTailKernelCheck

namespace SectorLisp.X86.FirmwareAdmittedAtomForwardDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft

/- NONIMPORT BODY FRAGMENT. The actual tail4 and prefix6 modules must be
   independently sealed before their real imports are selected by the owner. -/
theorem compatible_runtime_atom_first_return_goal
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {semantic : AssemblyConcrete.RuntimeEvalState} {limit reserve symbol : Nat}
    {arguments first rest environment : Ptr}
    (kind : AssemblyLisp.builtinKind symbol=.atom)
    (cell : AssemblyLisp.fetch semantic.eval arguments=some (first,rest)) :
    SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeApplyFirstReturnGoal
      Compatible Protected semantic semantic limit reserve (.atom symbol) arguments environment
      (AssemblyLisp.atomResult first) [] := by
  have tag := (pure_builtin_singleton_tags symbol).1 kind
  subst symbol
  intro before parent invariant initial
  obtain ⟨actualPrefix,code,entry,stack⟩ :=
    atom_prefix6_admitted (Protected := Protected) parent.functionWord kind parent.code parent.entry semantic.eval.world
  have upper : ((builtinHeader4 (applyDispatch false before)).regs .sp).toNat+1<32768 := by
    simpa only [stack] using parent.room.upper
  have last := atom_tail_admitted_first_return (Protected := Protected) code entry upper semantic.eval.world
  have lastAtParent : AdmittedBiosUntil Protected
      (fun out => (before.regs .sp).toNat<(out.regs .sp).toNat) 4
      (builtinHeader4 (applyDispatch false before))
      (applyAtomRun false false false before) semantic.eval.world semantic.eval.world [] := by
    simpa only [stack,applyAtomRun] using last
  have actual : AdmittedBiosUntil Protected
      (fun out => (before.regs .sp).toNat<(out.regs .sp).toNat) 10
      before (applyAtomRun false false false before) semantic.eval.world semantic.eval.world [] := by
    simpa only [List.append_nil] using actualPrefix.append_until lastAtParent
  obtain ⟨post,spare,eventSound,worldSound,cpu,bios⟩ := runtime_apply_atom_observed_goal cell
    before parent invariant 10 (applyAtomRun false false false before) semantic.eval.world []
    (admitted_until_erases actual)
  have finalCompatible := admitted_until_compatible_new transport actual initial
  exact ⟨10,applyAtomRun false false false before,semantic.eval.world,[],actual,post,spare,
    eventSound,worldSound,cpu,bios,finalCompatible⟩

theorem compatible_runtime_atom_original_goal_pair
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {semantic : AssemblyConcrete.RuntimeEvalState} {limit reserve symbol : Nat}
    {arguments first rest environment : Ptr}
    (kind : AssemblyLisp.builtinKind symbol=.atom)
    (cell : AssemblyLisp.fetch semantic.eval arguments=some (first,rest)) :
    SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeApplyFirstReturnGoal
      Compatible Protected semantic semantic limit reserve (.atom symbol) arguments environment
      (AssemblyLisp.atomResult first) [] ∧
    SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeApplyObservedGoal
      Compatible Protected semantic semantic limit reserve (.atom symbol) arguments environment
      (AssemblyLisp.atomResult first) [] := by
  refine ⟨compatible_runtime_atom_first_return_goal transport kind cell,?_⟩
  intro before parent invariant initial count out after events run
  obtain ⟨post,spare,eventSound,worldSound,cpu,bios⟩ := runtime_apply_atom_kind_observed_goal kind cell
    before parent invariant count out after events (admitted_until_erases run)
  exact ⟨post,spare,eventSound,worldSound,cpu,bios,admitted_until_compatible_new transport run initial⟩

end SectorLisp.X86.FirmwareAdmittedAtomForwardDraft

#print axioms SectorLisp.X86.FirmwareAdmittedAtomForwardDraft.compatible_runtime_atom_first_return_goal
#print axioms SectorLisp.X86.FirmwareAdmittedAtomForwardDraft.compatible_runtime_atom_original_goal_pair
