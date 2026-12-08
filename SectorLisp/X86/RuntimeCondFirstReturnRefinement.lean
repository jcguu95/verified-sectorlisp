import SectorLisp.X86.EvalCondObservedEntry
import SectorLisp.X86.RuntimeNilFirstReturnRefinement

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- Evcon's constructive goal uses the same common initial entry/invariant
and complete Eval-style caller post as its universal observed-return target.
A finite actual first return and exact represented world/events are produced. -/
def RuntimeEvconFirstReturnGoal (input output : AssemblyConcrete.RuntimeEvalState) (limit reserve : Nat)
    (clauses environment result : Ptr) (events : List BiosEvent) : Prop :=
  ∀ before : State, RuntimeEvconEntry input before limit reserve clauses environment →
    RuntimeRecursiveInvariant input →
    ∃ (count : Nat) (actual : State),
      BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        count before actual input.eval.world output.eval.world events ∧
      EvalProcedurePost input.eval output.eval before actual result ∧ RuntimeSpareRep output actual limit ∧
      ArchitectureCore.Steps count before actual ∧
      BiosExecution count before actual input.eval.world output.eval.world events

/-- The actual decoded COND10 prefix and the constructive Evcon IH form a
finite complete execution. First-stop extraction supplies a genuine original
Eval return; the uniform observed Evcon IH then proves its full actual post.
Both child IHs are explicit mutual-recursion obligations, with no supplied
child endpoint/count or primitive oracle. The prefix is a silent tail transfer
at unchanged stack depth and contributes no additional GC. -/
theorem runtime_eval_cond_first_return_of_evcon {input output : AssemblyConcrete.RuntimeEvalState}
    {limit reserve address : Nat} {clauses environment result : Ptr} {events : List BiosEvent}
    {before : State}
    (parent : RuntimeEvalEntry input before limit reserve (.cell address) environment)
    (invariant : RuntimeRecursiveInvariant input)
    (cell : AssemblyLisp.fetch input.eval (.cell address)=some (.atom 18,clauses))
    (evconExists : RuntimeEvconFirstReturnGoal input output limit reserve clauses environment result events)
    (evconObserved : RuntimeEvconObservedGoal input output limit reserve clauses environment result events) :
    ∃ (count : Nat) (actual : State),
      BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        count before actual input.eval.world output.eval.world events ∧
      EvalProcedurePost input.eval output.eval before actual result ∧ RuntimeSpareRep output actual limit ∧
      ArchitectureCore.Steps count before actual ∧
      BiosExecution count before actual input.eval.world output.eval.world events := by
  have dispatchTrace := eval_cond_dispatch_bios parent.representation.runtime.evaluation cell
    parent.expressionWord parent.direction parent.code parent.entry false
  have child := runtime_evcon_entry_of_cond parent dispatchTrace.2
  obtain ⟨childCount,expected,childFirst,childPost,childRep,childCpu,childBios⟩ :=
    evconExists (evalCondRun false before) child invariant
  have fullBios : BiosExecution (10+childCount) before expected input.eval.world output.eval.world events := by
    simpa only [List.nil_append] using bios_execution_append dispatchTrace.1 childBios
  have fullPost := eval_tail_post_compose (eval_cond_entry_tail_frame dispatchTrace.2) childPost parent.room.upper
  have crossed : (before.regs .sp).toNat<(expected.regs .sp).toNat := by
    rw [fullPost.stack]
    change (before.regs .sp).toNat < ((before.regs .sp).toNat+2)%65536
    have upper := parent.room.upper
    omega
  obtain ⟨count,actual,after,actualEvents,countBound,firstTrace,firstCpu,firstBios⟩ :=
    bios_execution_first_stop_exists
      (halt := fun current : State => (before.regs .sp).toNat<(current.regs .sp).toNat) fullBios crossed
  obtain ⟨post,rep,eventSound,worldSound,actualCpu,actualBios⟩ :=
    runtime_eval_cond_observed_goal_of_evcon cell evconObserved before parent invariant count actual after actualEvents firstTrace
  rw [worldSound,eventSound] at firstTrace actualBios
  exact ⟨count,actual,firstTrace,post,rep,actualCpu,actualBios⟩

/-- The conditional Eval constructor lifts Evcon's common constructive and
universal goals into the existing common Eval existence target. -/
theorem runtime_eval_cond_first_return_goal_of_evcon {input output : AssemblyConcrete.RuntimeEvalState}
    {limit reserve address : Nat} {clauses environment result : Ptr} {events : List BiosEvent}
    (cell : AssemblyLisp.fetch input.eval (.cell address)=some (.atom 18,clauses))
    (evconExists : RuntimeEvconFirstReturnGoal input output limit reserve clauses environment result events)
    (evconObserved : RuntimeEvconObservedGoal input output limit reserve clauses environment result events) :
    RuntimeEvalFirstReturnGoal input output limit reserve (.cell address) environment result events := by
  intro before parent invariant
  exact runtime_eval_cond_first_return_of_evcon parent invariant cell evconExists evconObserved

/-- Full COND branch lifting pairs actual Eval first-return existence and
correctness of every actual first return. The two uniform Evcon IHs must still
be discharged by the complete semantic mutual recursor; this composition
lemma alone does not prove general Evcon/evaluator/GC/binary refinement. -/
theorem runtime_eval_cond_first_return_refines_of_evcon {input output : AssemblyConcrete.RuntimeEvalState}
    {limit reserve address : Nat} {clauses environment result : Ptr} {events : List BiosEvent}
    (cell : AssemblyLisp.fetch input.eval (.cell address)=some (.atom 18,clauses))
    (evcon : RuntimeEvconFirstReturnGoal input output limit reserve clauses environment result events ∧
      RuntimeEvconObservedGoal input output limit reserve clauses environment result events) :
    RuntimeEvalFirstReturnGoal input output limit reserve (.cell address) environment result events ∧
      RuntimeEvalObservedGoal input output limit reserve (.cell address) environment result events :=
  ⟨runtime_eval_cond_first_return_goal_of_evcon cell evcon.1 evcon.2,
    runtime_eval_cond_observed_goal_of_evcon cell evcon.2⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.RuntimeEvconFirstReturnGoal
#print axioms SectorLisp.X86.runtime_eval_cond_first_return_of_evcon
#print axioms SectorLisp.X86.runtime_eval_cond_first_return_goal_of_evcon
#print axioms SectorLisp.X86.runtime_eval_cond_first_return_refines_of_evcon
