import SectorLisp.X86.RuntimeResourceBudget
import SectorLisp.X86.AdmittedAssocOriginalProvidersKernelCheck
import SectorLisp.X86.EvalSymbolObservedFirstReturn
import SectorLisp.X86.AdmittedEvalNilOriginalGoalsKernelCheck

namespace SectorLisp.X86.FirmwareAdmittedEvalSymbolCurrentDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft

/- SOURCE_ONLY / UNCOMPILED / NONIMPORT. Requires the independently qualified
full Assoc First provider and the original EvalSymbolObservedFirstReturn module.
No guessed module import and no successful child or expected endpoint input. -/
private theorem current_symbol_readonly_code {before after : State}
    (loaded : RuntimeCodeLoaded before) (frame : EvalReadOnly before after) :
    RuntimeCodeLoaded after := by
  intro i bound
  simpa [frame.memory,frame.segments] using loaded i bound

private theorem current_symbol_prefix {Protected : Address → Prop} {before : State}
    (code : RuntimeCodeLoaded before) (entry : before.ip=409)
    (nonzero : before.regs .ax≠0) (atom : (before.regs .ax).toNat<32768) (world : BiosWorld) :
    AdmittedBiosPrefix Protected (fun machine => (before.regs .sp).toNat<(machine.regs .sp).toNat)
      3 before (evalAtomSymbol false before) world world [] := by
  have f1 := eval_atom_test_frame false before
  have f2 := eval_atom_zero_frame false before
  have c1 := current_symbol_readonly_code code f1
  have c2 := current_symbol_readonly_code code f2
  have i1 := eval_atom_test_ip false entry
  have zero : (evalAtomTest false before).flags.zero=false := by
    cases flag : (evalAtomTest false before).flags.zero with
    | false => rfl
    | true => exact False.elim (nonzero ((eval_atom_test_flags false before).1.mp flag))
  have i2 : (evalAtomZero false before).ip=413 := by rw [eval_atom_zero_ip false entry,zero]; rfl
  have outside : ∀ {st out : State}, out.memory=st.memory → OutsideInterpreterWriteFrame st out := by
    intro st out same address protectedPoint
    exact congrFun same address
  have step1 : RuntimeCore.Step before (evalAtomTest false before) :=
    ⟨false,eval_atom_site_step code .test entry false⟩
  have step2 : RuntimeCore.Step (evalAtomTest false before) (evalAtomZero false before) :=
    ⟨false,eval_atom_site_step c1 .nilBranch i1 false⟩
  have step3 : RuntimeCore.Step (evalAtomZero false before) (evalAtomSymbol false before) :=
    ⟨false,eval_atom_site_step c2 .symbolBranch i2 false⟩
  have m2 : (evalAtomZero false before).memory=(evalAtomTest false before).memory :=
    f2.memory.trans f1.memory.symm
  have f3 := eval_atom_symbol_frame false before
  have m3 : (evalAtomSymbol false before).memory=(evalAtomZero false before).memory :=
    f3.memory.trans f2.memory.symm
  exact .cpu (by omega) step1 (outside f1.memory)
    (.cpu (by rw [congrFun f1.registers .sp]; omega) step2 (outside m2)
      (.cpu (by rw [congrFun f2.registers .sp]; omega) step3 (outside m3) (.zero _ _)))

/-- Original uniform Eval symbol First and Observed goals. The complete
native Assoc First is reached through the actual three instructions, then the
original observed theorem calibrates the already-constructed whole return. -/
theorem compatible_runtime_eval_symbol_original_goal_pair
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {semantic : AssemblyConcrete.RuntimeEvalState} {limit reserve symbol : Nat}
    {environment result : Ptr} (different : symbol≠0)
    (lookup : AssemblyLisp.Assoc semantic.eval.data.heap (.atom symbol) environment result) :
    AdmittedRuntimeEvalFirstReturnGoal Compatible Protected semantic semantic limit reserve
      (.atom symbol) environment result [] ∧
    AdmittedRuntimeEvalObservedGoal Compatible Protected semantic semantic limit reserve
      (.atom symbol) environment result [] := by
  constructor
  · intro before parent invariant initial
    have words := eval_symbol_input_word (semantic := semantic.eval) different parent.expressionBound parent.expressionWord
    have actualPrefix := current_symbol_prefix (Protected := Protected) parent.code parent.entry words.1 words.2 semantic.eval.world
    have frame := eval_atom_symbol_frame false before
    have evalRep := eval_readonly_memory parent.representation.runtime.evaluation frame
    have rep := runtime_spare_readonly_rep parent.representation evalRep frame.memory frame.segments
    have code := current_symbol_readonly_code parent.code frame
    have ip := (eval_atom_symbol_steps parent.code parent.entry words.1 words.2 false).2
    have es : before.segments .es=before.segments .ds :=
      parent.es.trans parent.representation.runtime.evaluation.heap.ds.symm
    have prefixEs : (evalAtomSymbol false before).segments .es=(evalAtomSymbol false before).segments .ds := by
      rw [frame.segments]; exact es
    have lower : 512≤(before.regs .sp).toNat := by have room := parent.room.lower; omega
    obtain ⟨misses,out,counted,first,assocPost,spare,assocCpu,assocBios,compatible⟩ :=
      FirmwareAdmittedAssocFirstCurrentDraft.admitted_runtime_assoc_semantic_first_return transport
        semantic.eval.world lookup rep code ip parent.expressionBound
        ((congrFun frame.registers .ax).trans parent.expressionWord)
        ((congrFun frame.registers .dx).trans parent.environmentWord)
        ((congrFun frame.registers .bx).trans parent.bx) prefixEs
        (frame.direction.trans parent.direction)
        ((congrFun frame.segments .cs).trans parent.cs) ((congrFun frame.segments .ss).trans parent.ss)
        (by rw [frame.registers]; exact lower) (by rw [frame.registers]; exact parent.room.upper)
        (actualPrefix.compatible transport initial)
    have same : AdmittedBiosUntil Protected
        (fun machine => (before.regs .sp).toNat<(machine.regs .sp).toNat)
        (4*misses+8) (evalAtomSymbol false before) out semantic.eval.world semantic.eval.world [] := by
      simpa only [congrFun frame.registers .sp] using first
    have whole := actualPrefix.append_until same
    obtain ⟨post,fullSpare,eventSound,worldSound,cpu,bios⟩ :=
      runtime_eval_symbol_observed_goal different lookup before parent invariant
        (3+(4*misses+8)) out semantic.eval.world [] (admitted_until_erases whole)
    exact ⟨3+(4*misses+8),out,semantic.eval.world,[],whole,post,fullSpare,eventSound,worldSound,cpu,bios,compatible⟩
  · intro before parent invariant initial count out next events actual
    obtain ⟨post,spare,eventSound,worldSound,cpu,bios⟩ :=
      runtime_eval_symbol_observed_goal different lookup before parent invariant count out next events
        (admitted_until_erases actual)
    exact ⟨post,spare,eventSound,worldSound,cpu,bios,admitted_until_compatible_new transport actual initial⟩

end SectorLisp.X86.FirmwareAdmittedEvalSymbolCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedEvalSymbolCurrentDraft.compatible_runtime_eval_symbol_original_goal_pair

namespace SectorLisp.X86.FirmwareAdmittedEvalAtomResourceCurrentDraft

/- SOURCE_ONLY / UNCOMPILED / NONIMPORT. Original RuntimeEvalResourceBudget
atom family: direct NIL uses the sealed provider; nonzero symbol uses the
independent genuine symbol pair. No new resource or machine hypothesis. -/
theorem compatible_runtime_eval_resource_atom_original_goals
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : FirmwareAdmittedTransportDraft.AdmittedCompatibleTransport Compatible Protected)
    {policy : AssemblyConcrete.StackPolicy} {input output : AssemblyConcrete.RuntimeEvalState}
    {limit reserve symbol : Nat} {environment result : Ptr} {events : List BiosEvent}
    (budget : RuntimeEvalResourceBudget policy limit input (.atom symbol)
      environment output result events reserve) :
    ContextualFirmwareDesignDraft.AdmittedRuntimeEvalFirstReturnGoal
      Compatible Protected input output limit reserve (.atom symbol) environment result events ∧
    ContextualFirmwareDesignDraft.AdmittedRuntimeEvalObservedGoal
      Compatible Protected input output limit reserve (.atom symbol) environment result events := by
  cases budget with
  | nil st environment =>
    exact FirmwareAdmittedNilSemanticDraft.compatible_runtime_eval_nil_original_goal_pair transport
  | symbol nonzero association =>
    exact FirmwareAdmittedEvalSymbolCurrentDraft.compatible_runtime_eval_symbol_original_goal_pair
      transport nonzero association

end SectorLisp.X86.FirmwareAdmittedEvalAtomResourceCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedEvalAtomResourceCurrentDraft.compatible_runtime_eval_resource_atom_original_goals
