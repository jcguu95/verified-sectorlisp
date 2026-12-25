import SectorLisp.X86.EvalSymbolObservedFirstReturn
import SectorLisp.X86.RuntimeNilFirstReturnRefinement

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- Independently decoded finite symbol dispatch and Assoc lookup supply an
actual first return. TEST false is selected only for this existence witness.
The arbitrary first-stop count is then derived from the actual hit/miss proof;
no reader/printer firmware or successful machine completion is assumed. -/
theorem runtime_eval_symbol_count_first_return {semantic : AssemblyConcrete.RuntimeEvalState}
    {limit reserve symbol misses : Nat} {environment result : Ptr} {before : State}
    (parent : RuntimeEvalEntry semantic before limit reserve (.atom symbol) environment)
    (invariant : RuntimeRecursiveInvariant semantic) (different : symbol≠0)
    (lookup : AssemblyLisp.AssocCount semantic.eval.data.heap (.atom symbol) environment result misses) :
    ∃ actual : State,
      BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        (4*misses+11) before actual semantic.eval.world semantic.eval.world [] ∧
      EvalProcedurePost semantic.eval semantic.eval before actual result ∧ RuntimeSpareRep semantic actual limit ∧
      ArchitectureCore.Steps (4*misses+11) before actual ∧
      BiosExecution (4*misses+11) before actual semantic.eval.world semantic.eval.world [] := by
  have words := eval_symbol_input_word (semantic := semantic.eval) different parent.expressionBound parent.expressionWord
  have dispatchTrace := eval_atom_symbol_steps parent.code parent.entry words.1 words.2 false
  have frame := eval_atom_symbol_frame false before
  have prefixRep := eval_readonly_memory parent.representation.runtime.evaluation frame
  have prefixCode : RuntimeCodeLoaded (evalAtomSymbol false before) := by
    intro index inside
    simpa only [frame.memory,frame.segments] using parent.code index inside
  have es : before.segments .es=before.segments .ds :=
    parent.es.trans parent.representation.runtime.evaluation.heap.ds.symm
  have prefixEs : (evalAtomSymbol false before).segments .es=(evalAtomSymbol false before).segments .ds := by
    rw [frame.segments]
    exact es
  have lower : 512≤(before.regs .sp).toNat := by
    have room := parent.room.lower
    omega
  obtain ⟨fullOut,fullTrace,assocPost⟩ := assoc_count_refines lookup prefixRep.heap prefixCode dispatchTrace.2
    parent.expressionBound ((congrFun frame.registers .ax).trans parent.expressionWord)
    ((congrFun frame.registers .dx).trans parent.environmentWord)
    ((congrFun frame.registers .bx).trans parent.bx) prefixEs (frame.direction.trans parent.direction)
    ((congrFun frame.segments .cs).trans parent.cs) ((congrFun frame.segments .ss).trans parent.ss)
    (by rw [frame.registers]; exact lower) (by rw [frame.registers]; exact parent.room.upper)
  have raw := bios_execution_append
    (bios_execution_base_steps (eval_symbol_runtime_prefix parent.code parent.entry words.1 words.2 false)
      semantic.eval.world)
    (bios_execution_base_steps (RuntimeCore.base_steps_lift (LogicCore.base_steps_lift fullTrace)) semantic.eval.world)
  have fullBios : BiosExecution (4*misses+11) before fullOut semantic.eval.world semantic.eval.world [] := by
    simpa only [List.nil_append,show 3+(4*misses+8)=4*misses+11 from by omega] using raw
  have fullPost := assoc_post_transport (eval_readonly_assoc_frame frame) assocPost
  have crossed : (before.regs .sp).toNat<(fullOut.regs .sp).toNat := by
    rw [fullPost.stack]
    change (before.regs .sp).toNat < ((before.regs .sp).toNat+2)%65536
    have upper := parent.room.upper
    omega
  obtain ⟨count,actual,after,events,countBound,first,firstCpu,firstBios⟩ :=
    bios_execution_first_stop_exists
      (halt := fun current : State => (before.regs .sp).toNat<(current.regs .sp).toNat) fullBios crossed
  obtain ⟨countSame,post,evaluation,worldSame,eventsEmpty,cpu,bios⟩ :=
    eval_symbol_count_observed_first_return different lookup parent.representation.runtime.evaluation
      parent.code parent.entry parent.expressionBound parent.expressionWord parent.environmentWord parent.bx
      es parent.direction parent.cs parent.ss lower parent.room.upper first
  have procedure := eval_readonly_procedure_post parent.code post evaluation
  have rep := runtime_spare_readonly_rep parent.representation evaluation post.memory post.segments
  rw [countSame,worldSame,eventsEmpty] at first bios
  rw [countSame] at cpu
  exact ⟨actual,first,procedure,rep,cpu,bios⟩

/-- Counted lookup supplies the common Eval first-return existence goal. -/
theorem runtime_eval_symbol_count_first_return_goal {semantic : AssemblyConcrete.RuntimeEvalState}
    {limit reserve symbol misses : Nat} {environment result : Ptr}
    (different : symbol≠0)
    (lookup : AssemblyLisp.AssocCount semantic.eval.data.heap (.atom symbol) environment result misses) :
    RuntimeEvalFirstReturnGoal semantic semantic limit reserve (.atom symbol) environment result [] := by
  intro before parent invariant
  obtain ⟨actual,first,post,rep,cpu,bios⟩ := runtime_eval_symbol_count_first_return parent invariant different lookup
  exact ⟨4*misses+11,actual,first,post,rep,cpu,bios⟩

/-- Ordinary lookup semantics determines a finite miss index. Machine count
and endpoint are produced by the decoded execution, never supplied by caller. -/
theorem runtime_eval_symbol_first_return_goal {semantic : AssemblyConcrete.RuntimeEvalState}
    {limit reserve symbol : Nat} {environment result : Ptr} (different : symbol≠0)
    (lookup : AssemblyLisp.Assoc semantic.eval.data.heap (.atom symbol) environment result) :
    RuntimeEvalFirstReturnGoal semantic semantic limit reserve (.atom symbol) environment result [] := by
  obtain ⟨misses,counted⟩ := AssemblyLisp.assoc_count_of_semantics lookup
  exact runtime_eval_symbol_count_first_return_goal different counted

/-- Complete symbol base case: actual first-return existence and correctness
of every actual first return, with original caller/heap/name/cache/spare and
exact world/events. The lookup relation retains first-binding precedence. -/
theorem runtime_eval_symbol_first_return_refines {semantic : AssemblyConcrete.RuntimeEvalState}
    {limit reserve symbol : Nat} {environment result : Ptr} (different : symbol≠0)
    (lookup : AssemblyLisp.Assoc semantic.eval.data.heap (.atom symbol) environment result) :
    RuntimeEvalFirstReturnGoal semantic semantic limit reserve (.atom symbol) environment result [] ∧
      RuntimeEvalObservedGoal semantic semantic limit reserve (.atom symbol) environment result [] := by
  exact ⟨runtime_eval_symbol_first_return_goal different lookup,runtime_eval_symbol_observed_goal different lookup⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.runtime_eval_symbol_count_first_return
#print axioms SectorLisp.X86.runtime_eval_symbol_count_first_return_goal
#print axioms SectorLisp.X86.runtime_eval_symbol_first_return_goal
#print axioms SectorLisp.X86.runtime_eval_symbol_first_return_refines
