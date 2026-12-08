import SectorLisp.X86.RuntimeStackRoom
import SectorLisp.X86.EvalCondProcedure
import SectorLisp.X86.EvconProcedureCompose
import SectorLisp.X86.ApplyBodyEntry
import SectorLisp.X86.ResolveAssociation

namespace SectorLisp.X86

open AssemblyConcrete

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

private theorem tail_room_same_stack {input output : RuntimeEvalState} {before entryState : State}
    {limit parentReserve childReserve : Nat}
    (room : RuntimeStackRoom input before limit parentReserve) (covered : childReserve≤parentReserve)
    (stack : entryState.regs .sp=before.regs .sp) (fields : output.eval.atomicFields=input.eval.atomicFields) :
    RuntimeStackRoom output entryState limit childReserve := by
  have zeroStack : entryState.regs .sp=before.regs .sp-BitVec.ofNat 16 0 := by simpa using stack
  exact runtime_stack_room_child room (by simpa only [Nat.zero_add] using covered) zeroStack fields

/-- Actual COND dispatch is a tail transfer to Evcon390. Its decoded entry
frame derives unchanged SP, and max16 bounds the unchanged child reserve. -/
theorem eval_cond_actual_stack_room {semantic : RuntimeEvalState} {before entryState : State}
    {limit reserve : Nat} {clauses : Ptr}
    (room : RuntimeStackRoom semantic before limit (max 16 reserve))
    (post : EvalCondEntryPost semantic.eval before entryState clauses) :
    RuntimeStackRoom semantic entryState limit reserve :=
  tail_room_same_stack room (Nat.le_max_right _ _)
    (eval_cond_entry_tail_frame post).stack rfl

/-- The actual predicate PUSH/MOV/LODSW/CALL frame derives the four-byte
entry decrement. Whole Evcon room therefore supplies predicate Eval room. -/
theorem evcon_predicate_actual_stack_room {semantic : RuntimeEvalState} {before : State}
    {limit predicateReserve continuationReserve : Nat}
    (room : RuntimeStackRoom semantic before limit (evconStackReserve predicateReserve continuationReserve)) :
    RuntimeStackRoom semantic (evconPrep4 before) limit predicateReserve := by
  have bounds := evcon_stack_reserve_bounds predicateReserve continuationReserve
  have stack : (evconPrep4 before).regs .sp=before.regs .sp-BitVec.ofNat 16 4 := by
    rw [(evcon_prep_frame before).1]
    apply BitVec.eq_of_toNat_eq
    have bound := (before.regs .sp).isLt
    have two : (2 : Word).toNat=2 := by decide
    simp only [BitVec.toNat_sub,BitVec.toNat_ofNat,two]
    omega
  exact runtime_stack_room_child room bounds.2.1 stack rfl

/-- Predicate RET, clause POP, and chosen PUSH/POP restore the original SP
before selected-body Eval. The actual continuation posts derive this identity;
concrete predicate semantics derive the updated atomic map. -/
theorem evcon_selected_actual_stack_room {readerContext : AssemblyReader.ReaderContext}
    {printContext : AssemblyPrinter.PrintContext} {input middle : RuntimeEvalState}
    {before returned entryState : State} {limit predicateReserve bodyReserve : Nat}
    {clauses test environment predicate currentClause bodyTail body : Ptr} {events : List BiosEvent}
    (room : RuntimeStackRoom input before limit (evconStackReserve predicateReserve bodyReserve))
    (predicateRun : AssemblyConcrete.Eval readerContext printContext input test environment middle predicate events)
    (post : EvconPredicateReturnPost input.eval middle.eval before returned clauses predicate)
    (bodyPost : EvconBodyContinuationPost middle.eval returned entryState currentClause bodyTail body) :
    RuntimeStackRoom middle entryState limit bodyReserve := by
  obtain ⟨restored,restoreFrame,selectedPost⟩ := bodyPost
  have stack : entryState.regs .sp=before.regs .sp := by
    rw [selectedPost.stack,restoreFrame.stack,post.stack]
    apply BitVec.eq_of_toNat_eq
    have bound := (before.regs .sp).isLt
    simp only [BitVec.toNat_add,BitVec.toNat_sub]
    omega
  exact tail_room_same_stack room (evcon_stack_reserve_bounds predicateReserve bodyReserve).2.2 stack
    (eval_atomic_fields predicateRun)

/-- A NIL predicate return and the real skipped-tail MOV form a tail transfer
at the original SP. Existing actual tail-frame proof supplies that identity. -/
theorem evcon_skipped_actual_stack_room {readerContext : AssemblyReader.ReaderContext}
    {printContext : AssemblyPrinter.PrintContext} {input middle : RuntimeEvalState}
    {before returned entryState : State} {limit predicateReserve tailReserve : Nat}
    {clauses test environment tail : Ptr} {events : List BiosEvent}
    (room : RuntimeStackRoom input before limit (evconStackReserve predicateReserve tailReserve))
    (predicateRun : AssemblyConcrete.Eval readerContext printContext input test environment middle (.atom 0) events)
    (post : EvconPredicateReturnPost input.eval middle.eval before returned clauses (.atom 0))
    (skipPost : EvconSkipPost middle.eval returned entryState tail) :
    RuntimeStackRoom middle entryState limit tailReserve :=
  tail_room_same_stack room (evcon_stack_reserve_bounds predicateReserve tailReserve).2.2
    (evcon_skipped_tail_frame post skipPost).stack (eval_atomic_fields predicateRun)

/-- Actual anonymous prefix/Pairlis/EvCadr consumes its saved lambda word and
restores the original Apply SP at body Eval409. Pairlis only changes data, so
the body's reserve and field separation follow from max16 parent room. -/
theorem apply_anonymous_body_actual_stack_room {semantic : RuntimeEvalState}
    {before entryState : State} {limit bodyReserve : Nat} {data : Lisp.State}
    {functionTail parameters extended bodyTail body : Ptr}
    (room : RuntimeStackRoom semantic before limit (max 16 bodyReserve))
    (post : ApplyBodyEntryPost semantic.eval before entryState data functionTail parameters extended bodyTail body
      (runtimeNames semantic) semantic.finish) :
    RuntimeStackRoom (runtimePairlis semantic data) entryState limit bodyReserve := by
  have contract := apply_body_entry_contract post
  exact tail_room_same_stack room (Nat.le_max_right _ _) contract.2.2.2.2.2.2.2.1 rfl

/-- Actual named dispatch/Assoc/POP reaches recursive Apply334 with original
SP. This tail transfer needs the same child reserve, with no accumulated
per-resolution stack depth and no assumed lookup machine result. -/
theorem apply_named_actual_stack_room {semantic : RuntimeEvalState} {before entryState : State}
    {limit childReserve : Nat} {function arguments environment : Ptr}
    (room : RuntimeStackRoom semantic before limit (max 16 childReserve))
    (post : ResolveApplyEntryPost semantic.eval before entryState function arguments environment) :
    RuntimeStackRoom semantic entryState limit childReserve :=
  tail_room_same_stack room (Nat.le_max_right _ _) post.frame.stack rfl

end SectorLisp.X86

#print axioms SectorLisp.X86.eval_cond_actual_stack_room
#print axioms SectorLisp.X86.evcon_predicate_actual_stack_room
#print axioms SectorLisp.X86.evcon_selected_actual_stack_room
#print axioms SectorLisp.X86.evcon_skipped_actual_stack_room
#print axioms SectorLisp.X86.apply_anonymous_body_actual_stack_room
#print axioms SectorLisp.X86.apply_named_actual_stack_room
