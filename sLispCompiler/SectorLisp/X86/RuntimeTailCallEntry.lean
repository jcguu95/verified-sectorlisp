import SectorLisp.X86.RuntimeChildCallEntry

namespace SectorLisp.X86

open AssemblyConcrete

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

private theorem runtime_tail_pointer_mono {oldNext newNext : Nat} {pointer : Ptr}
    (order : oldNext≤newNext) (bound : PtrInHeap oldNext pointer) :
    PtrInHeap newNext pointer := by
  cases pointer with
  | atom symbol => exact bound
  | cell address => exact Nat.lt_of_lt_of_le bound order

/-- A changed semantic state or environment is permitted only with actual
representation, stack room and typed environment evidence. This helper
constructs the common contract; it assumes neither a child entry contract
nor a child execution. -/
private theorem runtime_tail_common {input output : RuntimeEvalState} {before entryState : State}
    {limit parentReserve childReserve : Nat} {oldEnvironment newEnvironment : Ptr}
    (parent : RuntimeCallPre input before limit parentReserve oldEnvironment)
    (rep : RuntimeSpareRep output entryState limit)
    (room : RuntimeStackRoom output entryState limit childReserve)
    (code : RuntimeCodeLoaded entryState) (segments : entryState.segments=before.segments)
    (bx : entryState.regs .bx=before.regs .bx)
    (direction : entryState.flags.direction=before.flags.direction)
    (environmentWord : entryState.regs .dx=encodePtr newEnvironment)
    (environmentBound : PtrInHeap output.eval.data.next newEnvironment) :
    RuntimeCallPre output entryState limit childReserve newEnvironment :=
  ⟨rep,code,(congrFun segments .cs).trans parent.cs,(congrFun segments .ss).trans parent.ss,
    (congrFun segments .es).trans parent.es,bx.trans parent.bx,direction.trans parent.direction,
    room,environmentWord,environmentBound⟩

/-- The real ten-instruction COND dispatch supplies uniform Evcon390 input
without a new return word. Its typed clauses and actual tail frame determine
all control fields, and max16 parent room covers the Evcon reserve. -/
theorem eval_cond_runtime_call_entry {semantic : RuntimeEvalState} {before entryState : State}
    {limit reserve : Nat} {clauses environment : Ptr}
    (parent : RuntimeCallPre semantic before limit (max 16 reserve) environment)
    (rep : RuntimeSpareRep semantic entryState limit)
    (post : EvalCondEntryPost semantic.eval before entryState clauses) :
    RuntimeEvconEntry semantic entryState limit reserve clauses environment := by
  have frame := eval_cond_entry_tail_frame post
  have room := eval_cond_actual_stack_room parent.room post
  have common := runtime_tail_common parent rep room post.code frame.segments frame.bx frame.direction
    (frame.environment.trans parent.environmentWord) parent.environmentBound
  exact ⟨common,post.entry,post.clausesWord,post.clausesBound⟩

/-- After a genuine predicate semantic derivation and actual predicate/body
posts, the chosen branch supplies uniform body Eval409 input. The old
caller environment remains live by the actual predicate heap-order post;
the body pointer comes from the actual selected fetches. -/
theorem evcon_selected_runtime_call_entry {readerContext : AssemblyReader.ReaderContext}
    {printContext : AssemblyPrinter.PrintContext} {input middle : RuntimeEvalState}
    {before returned entryState : State} {limit predicateReserve bodyReserve : Nat}
    {clauses test environment predicate currentClause bodyTail body : Ptr} {events : List BiosEvent}
    (parent : RuntimeCallPre input before limit (evconStackReserve predicateReserve bodyReserve) environment)
    (predicateRun : AssemblyConcrete.Eval readerContext printContext input test environment middle predicate events)
    (rep : RuntimeSpareRep middle entryState limit)
    (post : EvconPredicateReturnPost input.eval middle.eval before returned clauses predicate)
    (bodyPost : EvconBodyContinuationPost middle.eval returned entryState currentClause bodyTail body) :
    RuntimeEvalEntry middle entryState limit bodyReserve body environment := by
  have room := evcon_selected_actual_stack_room parent.room predicateRun post bodyPost
  have reserveLower := (evcon_stack_reserve_bounds predicateReserve bodyReserve).1
  have stackLower := parent.room.lower
  have frame := evcon_selected_tail_frame post bodyPost parent.ss (by omega) parent.room.upper
  obtain ⟨restored,restoreFrame,selectedPost⟩ := bodyPost
  have envBound := runtime_tail_pointer_mono frame.heapOrder parent.environmentBound
  have common := runtime_tail_common parent rep room frame.code frame.segments frame.bx frame.direction
    (frame.environment.trans parent.environmentWord) envBound
  exact ⟨common,selectedPost.entry,selectedPost.body,selectedPost.bodyBound⟩

/-- A NIL predicate and actual skipped-tail post supply uniform Evcon390
input at the original SP. Semantic state changes are retained; the original
environment is transported using the proved heap-order frame. -/
theorem evcon_skipped_runtime_call_entry {readerContext : AssemblyReader.ReaderContext}
    {printContext : AssemblyPrinter.PrintContext} {input middle : RuntimeEvalState}
    {before returned entryState : State} {limit predicateReserve tailReserve : Nat}
    {clauses test environment tail : Ptr} {events : List BiosEvent}
    (parent : RuntimeCallPre input before limit (evconStackReserve predicateReserve tailReserve) environment)
    (predicateRun : AssemblyConcrete.Eval readerContext printContext input test environment middle (.atom 0) events)
    (rep : RuntimeSpareRep middle entryState limit)
    (post : EvconPredicateReturnPost input.eval middle.eval before returned clauses (.atom 0))
    (skipPost : EvconSkipPost middle.eval returned entryState tail) :
    RuntimeEvconEntry middle entryState limit tailReserve tail environment := by
  have room := evcon_skipped_actual_stack_room parent.room predicateRun post skipPost
  have frame := evcon_skipped_tail_frame post skipPost
  have envBound := runtime_tail_pointer_mono frame.heapOrder parent.environmentBound
  have common := runtime_tail_common parent rep room frame.code frame.segments frame.bx frame.direction
    (frame.environment.trans parent.environmentWord) envBound
  exact ⟨common,skipPost.entry,skipPost.clauses,skipPost.clausesBound⟩

/-- Pairlis/EvCadr restores the original Apply SP while establishing the new
extended environment in DX. Both body/environment words and bounds are
extracted from the actual body-entry contract, never from the old DX. -/
theorem apply_anonymous_runtime_call_entry {semantic : RuntimeEvalState}
    {before entryState : State} {limit bodyReserve : Nat} {data : Lisp.State}
    {functionTail parameters oldEnvironment extended bodyTail body : Ptr}
    (parent : RuntimeCallPre semantic before limit (max 16 bodyReserve) oldEnvironment)
    (rep : RuntimeSpareRep (runtimePairlis semantic data) entryState limit)
    (post : ApplyBodyEntryPost semantic.eval before entryState data functionTail parameters extended bodyTail body
      (runtimeNames semantic) semantic.finish) :
    RuntimeEvalEntry (runtimePairlis semantic data) entryState limit bodyReserve body extended := by
  have room := apply_anonymous_body_actual_stack_room parent.room post
  obtain ⟨_,code,entry,bodyWord,bodyBound,envWord,envBound,_,bx,segments,direction,_,_,_,_⟩ :=
    apply_body_entry_contract post
  have common := runtime_tail_common parent rep room code segments bx direction envWord envBound
  exact ⟨common,entry,bodyWord,bodyBound⟩

/-- Real named dispatch/Assoc/POP supplies recursive Apply334 at the original
SP, with resolved function and original arguments/environment. Lookup posts
supply both input pointer bounds; no recursive Apply result is assumed. -/
theorem apply_named_runtime_call_entry {semantic : RuntimeEvalState} {before entryState : State}
    {limit childReserve : Nat} {function arguments environment : Ptr}
    (parent : RuntimeCallPre semantic before limit (max 16 childReserve) environment)
    (rep : RuntimeSpareRep semantic entryState limit)
    (post : ResolveApplyEntryPost semantic.eval before entryState function arguments environment) :
    RuntimeApplyEntry semantic entryState limit childReserve function arguments environment := by
  have room := apply_named_actual_stack_room parent.room post
  have frame := post.frame
  have common := runtime_tail_common parent rep room frame.code frame.segments frame.bx frame.direction
    post.environmentWord parent.environmentBound
  exact ⟨common,post.entry,post.functionWord,post.functionBound,post.argumentWord,post.argumentBound⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.eval_cond_runtime_call_entry
#print axioms SectorLisp.X86.evcon_selected_runtime_call_entry
#print axioms SectorLisp.X86.evcon_skipped_runtime_call_entry
#print axioms SectorLisp.X86.apply_anonymous_runtime_call_entry
#print axioms SectorLisp.X86.apply_named_runtime_call_entry
