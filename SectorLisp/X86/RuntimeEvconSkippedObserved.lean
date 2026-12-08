import SectorLisp.X86.EvconObservedPredicateReturn
import SectorLisp.X86.EvconObservedContinuationEntry

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- The skipped concrete Evcon constructor lifts its uniform predicate Eval
and recursive tail Evcon observed IHs. Actual prefix and first child return
supply the predicate post; the actual current-tail MOV supplies the tail
entry. The original caller SP, heap/spare, world, ordered effects and complete
machine erasures are conclusions. Both IHs remain mutual-recursion duties. -/
theorem runtime_evcon_skipped_observed_goal_of_callees
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {input middle output : AssemblyConcrete.RuntimeEvalState} {limit predicateReserve tailReserve : Nat}
    {clauses clause rest test payload environment ignored tail result : Ptr}
    {firstEvents secondEvents : List BiosEvent}
    (clausesCell : AssemblyLisp.fetch input.eval clauses=some (clause,rest))
    (clauseCell : AssemblyLisp.fetch input.eval clause=some (test,payload))
    (predicateRun : AssemblyConcrete.Eval readerContext printContext input test environment middle (.atom 0) firstEvents)
    (currentTail : AssemblyLisp.fetch middle.eval clauses=some (ignored,tail))
    (predicateIH : RuntimeEvalObservedGoal input middle limit predicateReserve test environment (.atom 0) firstEvents)
    (tailIH : RuntimeEvconObservedGoal middle output limit tailReserve tail environment result secondEvents) :
    RuntimeEvconObservedGoal input output limit
      (AssemblyConcrete.evconStackReserve predicateReserve tailReserve) clauses environment result (firstEvents++secondEvents) := by
  intro before parent invariant count actual after actualEvents observed
  obtain ⟨predicateCount,returnedCount,returned,tailEvents,cost,eventOrder,first,guarded,last,predicatePost,predicateRep⟩ :=
    runtime_evcon_observed_predicate_return parent invariant clausesCell clauseCell predicateIH observed
  have bounds := AssemblyConcrete.evcon_stack_reserve_bounds predicateReserve tailReserve
  have floor := runtime_stack_room_prefix_floor parent.room (used := 4) (by omega)
  have returnedNat : (returned.regs .sp).toNat=(before.regs .sp).toNat-2 := by
    rw [predicatePost.stack]
    exact word_decrement_toNat (before.regs .sp) 2 (by have lower := floor.1; omega)
  have returnedUpper : (returned.regs .sp).toNat+3<32768 := by
    rw [returnedNat]
    have lower := floor.1
    have upper := parent.room.upper
    omega
  have returnedBounded : (returned.regs .sp).toNat+2≤(before.regs .sp).toNat := by
    rw [returnedNat]
    have lower := floor.1
    omega
  have nil : returned.regs .ax=0 := by simpa only [encodePtr] using predicatePost.result
  obtain ⟨auxiliary,remaining,skipCost,tailTrace,skipPost,tailRep⟩ := evcon_skipped_bounded_until
    predicateRep currentTail predicatePost.savedClauses nil predicatePost.code predicatePost.entry
    (predicatePost.bx.trans parent.bx) returnedUpper returnedBounded
    (fun current below crossed => by omega) last
  have tailEntry := evcon_skipped_runtime_call_entry parent.toRuntimeCallPre predicateRun tailRep predicatePost skipPost
  have originalFrame := evcon_skipped_tail_frame predicatePost skipPost
  have childTrace : BiosExecutionUntil
      (fun current => ((evconSkipped auxiliary returned).regs .sp).toNat<(current.regs .sp).toNat)
      remaining (evconSkipped auxiliary returned) actual middle.eval.world after tailEvents := by
    simpa only [originalFrame.stack] using tailTrace
  have predicateSetup := evcon_predicate_runtime_spare_bios parent.representation clausesCell clauseCell
    parent.clausesWord parent.code parent.entry parent.cs parent.ss floor.1 parent.room.upper floor.2.2 floor.2.1
  have predicateEntry := evcon_predicate_post_runtime_call_entry parent.toRuntimeCallPre predicateSetup.2.2.1 predicateSetup.2.1
  have middleInvariant := runtime_eval_recursive_invariant predicateEntry invariant predicateRun
  obtain ⟨tailPost,outputRep,eventSound,worldSound,actualCpu,actualBios⟩ :=
    tailIH (evconSkipped auxiliary returned) tailEntry middleInvariant remaining actual after tailEvents childTrace
  have callerPost := evcon_skipped_procedure_compose predicatePost skipPost tailPost parent.room.upper
  exact ⟨callerPost,outputRep,eventOrder.trans (congrArg (fun suffix => firstEvents++suffix) eventSound),
    worldSound,bios_until_steps observed,bios_until_raw observed⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.runtime_evcon_skipped_observed_goal_of_callees
