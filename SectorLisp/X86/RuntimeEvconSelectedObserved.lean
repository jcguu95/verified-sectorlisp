import SectorLisp.X86.EvconObservedPredicateReturn
import SectorLisp.X86.EvconObservedSelectedEntry

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- The selected concrete Evcon constructor lifts uniform predicate/body
Eval observed IHs. The original actual trace supplies the first predicate
return and selected current-body prefix. Complete semantic predicate Eval
preserves atomic maps and the recursive invariant; actual frames transport
body resources and the original caller. No child endpoint/count is an input.
Both uniform IHs remain obligations of the eventual mutual recursor. -/
theorem runtime_evcon_selected_observed_goal_of_callees
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {input middle output : AssemblyConcrete.RuntimeEvalState} {limit predicateReserve bodyReserve : Nat}
    {clauses clause initialRest test payload environment predicate currentClause currentRest ignored bodyTail body bodyRest result : Ptr}
    {firstEvents secondEvents : List BiosEvent}
    (clausesCell : AssemblyLisp.fetch input.eval clauses=some (clause,initialRest))
    (clauseCell : AssemblyLisp.fetch input.eval clause=some (test,payload))
    (predicateRun : AssemblyConcrete.Eval readerContext printContext input test environment middle predicate firstEvents)
    (nonNil : predicate≠.atom 0)
    (currentClauses : AssemblyLisp.fetch middle.eval clauses=some (currentClause,currentRest))
    (currentTail : AssemblyLisp.fetch middle.eval currentClause=some (ignored,bodyTail))
    (currentBody : AssemblyLisp.fetch middle.eval bodyTail=some (body,bodyRest))
    (predicateIH : RuntimeEvalObservedGoal input middle limit predicateReserve test environment predicate firstEvents)
    (bodyIH : RuntimeEvalObservedGoal middle output limit bodyReserve body environment result secondEvents) :
    RuntimeEvconObservedGoal input output limit
      (AssemblyConcrete.evconStackReserve predicateReserve bodyReserve) clauses environment result (firstEvents++secondEvents) := by
  intro before parent invariant count actual after actualEvents observed
  obtain ⟨predicateCount,returnedCount,returned,tailEvents,cost,eventOrder,first,guarded,last,predicatePost,predicateRep⟩ :=
    runtime_evcon_observed_predicate_return parent invariant clausesCell clauseCell predicateIH observed
  have bounds := AssemblyConcrete.evcon_stack_reserve_bounds predicateReserve bodyReserve
  have floor := runtime_stack_room_prefix_floor parent.room (used := 4) (by omega)
  have returnedNat : (returned.regs .sp).toNat=(before.regs .sp).toNat-2 := by
    rw [predicatePost.stack]
    exact word_decrement_toNat (before.regs .sp) 2 (by have lower := floor.1; omega)
  have returnedLower : 512≤(returned.regs .sp).toNat := by rw [returnedNat]; have lower := floor.1; omega
  have returnedUpper : (returned.regs .sp).toNat+3<32768 := by
    rw [returnedNat]
    have lower := floor.1
    have upper := parent.room.upper
    omega
  have returnedBounded : (returned.regs .sp).toNat+2≤(before.regs .sp).toNat := by
    rw [returnedNat]
    have lower := floor.1
    omega
  have returnedFloor : limit<(returned.regs .sp).toNat := by
    rw [returnedNat]
    have below := floor.2.1
    omega
  have returnedAtomic : ∀ symbol car cdr, middle.eval.atomicFields symbol=some (car,cdr) →
      symbol+3<(returned.regs .sp).toNat := by
    intro symbol car cdr defined
    rw [AssemblyConcrete.eval_atomic_fields predicateRun] at defined
    have below := floor.2.2 symbol car cdr defined
    rw [returnedNat]
    omega
  obtain ⟨auxiliary,remaining,selectedCost,bodyTrace,bodyPost,bodyRep⟩ := evcon_selected_bounded_until
    predicateRep predicatePost.result predicatePost.resultBound nonNil predicatePost.savedClauses
    currentClauses currentTail currentBody predicatePost.code predicatePost.entry (predicatePost.bx.trans parent.bx)
    ((congrFun predicatePost.segments .cs).trans parent.cs) ((congrFun predicatePost.segments .ss).trans parent.ss)
    returnedLower returnedUpper returnedAtomic returnedFloor returnedBounded
    (fun current below crossed => by omega) last
  have bodyEntry := evcon_selected_runtime_call_entry parent.toRuntimeCallPre predicateRun bodyRep predicatePost bodyPost
  have originalLower : 514≤(before.regs .sp).toNat := by have lower := floor.1; omega
  have originalFrame := evcon_selected_tail_frame predicatePost bodyPost parent.ss originalLower parent.room.upper
  have childTrace : BiosExecutionUntil
      (fun current => ((evconSelectedBody (evconReturnDispatch auxiliary returned)).regs .sp).toNat<(current.regs .sp).toNat)
      remaining (evconSelectedBody (evconReturnDispatch auxiliary returned)) actual middle.eval.world after tailEvents := by
    simpa only [originalFrame.stack] using bodyTrace
  have predicateSetup := evcon_predicate_runtime_spare_bios parent.representation clausesCell clauseCell
    parent.clausesWord parent.code parent.entry parent.cs parent.ss floor.1 parent.room.upper floor.2.2 floor.2.1
  have predicateEntry := evcon_predicate_post_runtime_call_entry parent.toRuntimeCallPre predicateSetup.2.2.1 predicateSetup.2.1
  have middleInvariant := runtime_eval_recursive_invariant predicateEntry invariant predicateRun
  obtain ⟨bodyCallee,outputRep,eventSound,worldSound,actualCpu,actualBios⟩ :=
    bodyIH (evconSelectedBody (evconReturnDispatch auxiliary returned)) bodyEntry middleInvariant
      remaining actual after tailEvents childTrace
  have callerPost := evcon_selected_procedure_compose predicatePost bodyPost bodyCallee parent.ss originalLower parent.room.upper
  exact ⟨callerPost,outputRep,eventOrder.trans (congrArg (fun suffix => firstEvents++suffix) eventSound),
    worldSound,bios_until_steps observed,bios_until_raw observed⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.runtime_evcon_selected_observed_goal_of_callees
