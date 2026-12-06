import SectorLisp.X86.EvalTailFrame
import SectorLisp.X86.EvconPredicateBridge

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

private theorem evcon_compose_sub_add (x y : Word) : x-y+y=x := by
  apply BitVec.eq_of_toNat_eq
  have xb := x.isLt
  have yb := y.isLt
  simp only [BitVec.toNat_add,BitVec.toNat_sub]
  omega

/-- A selected-body entry changes only the consumed chosen-clause slot below
its source SP. Both bytes of all original caller words remain intact. -/
theorem evcon_selected_caller_word {semantic : AssemblyLisp.EvalState} {before out : State}
    {currentClause bodyTail body : Ptr} (post : EvconSelectedPost semantic before out currentClause bodyTail body)
    (ss : before.segments .ss = 0x7c0) (lower : 514 ≤ (before.regs .sp).toNat)
    (upper : (before.regs .sp).toNat+1 < 32768) {offset : Word}
    (above : (before.regs .sp).toNat ≤ offset.toNat) (bounded : offset.toNat+1 < 32768) :
    loadWord out .ss offset = loadWord before .ss offset := by
  have decremented : (before.regs .sp-2).toNat = (before.regs .sp).toNat-2 :=
    word_decrement_toNat (before.regs .sp) 2 (by omega)
  have storePoint : (physical (before.segments .ss) (before.regs .sp-2)).toNat =
      31744+((before.regs .sp).toNat-2) := by rw [ss,physical_boot_toNat,decremented]
  have point : (physical (before.segments .ss) offset).toNat = 31744+offset.toNat := by rw [ss,physical_boot_toNat]
  have next : (physical (before.segments .ss) offset+1).toNat = 31744+offset.toNat+1 := by
    rw [address_next_toNat (by rw [point]; omega),point]
  have first : out.memory (physical (before.segments .ss) offset) = before.memory (physical (before.segments .ss) offset) := by
    rw [post.memory]
    exact write16_interval_frame (address := physical (before.segments .ss) (before.regs .sp-2))
      (lower := 31744+((before.regs .sp).toNat-2)) (upper := 31744+(before.regs .sp).toNat)
      (by rw [storePoint]; omega) (by rw [storePoint]; omega) (by rw [storePoint]; omega)
      (Or.inr (by rw [point]; omega))
  have second : out.memory (physical (before.segments .ss) offset+1) = before.memory (physical (before.segments .ss) offset+1) := by
    rw [post.memory]
    exact write16_interval_frame (address := physical (before.segments .ss) (before.regs .sp-2))
      (lower := 31744+((before.regs .sp).toNat-2)) (upper := 31744+(before.regs .sp).toNat)
      (by rw [storePoint]; omega) (by rw [storePoint]; omega) (by rw [storePoint]; omega)
      (Or.inr (by rw [next]; omega))
  unfold loadWord read16
  rw [post.segments,first,second]

/-- Predicate return plus the actual selected continuation restores original
SP and all caller words. The body tail transfer retains current semantic state
and the exact old-heap identities established by predicate Eval. -/
theorem evcon_selected_tail_frame {input middle : AssemblyLisp.EvalState} {before returned entry : State}
    {clauses predicate currentClause bodyTail body : Ptr}
    (predicatePost : EvconPredicateReturnPost input middle before returned clauses predicate)
    (bodyEntry : EvconBodyContinuationPost middle returned entry currentClause bodyTail body)
    (ss : before.segments .ss = 0x7c0) (lower : 514 ≤ (before.regs .sp).toNat)
    (upper : (before.regs .sp).toNat+1 < 32768) : EvalTailFrame input middle before entry := by
  obtain ⟨restored,restoreFrame,selectedPost⟩ := bodyEntry
  have restoredStack : restored.regs .sp = before.regs .sp := by
    rw [restoreFrame.stack,predicatePost.stack]
    exact evcon_compose_sub_add _ _
  have restoredSegments : restored.segments = before.segments := restoreFrame.segments.trans predicatePost.segments
  have restoredSs := (congrFun restoredSegments .ss).trans ss
  have restoredLower : 514 ≤ (restored.regs .sp).toNat := by rw [restoredStack]; exact lower
  have restoredUpper : (restored.regs .sp).toNat+1 < 32768 := by rw [restoredStack]; exact upper
  refine ⟨selectedPost.representation,selectedPost.code,selectedPost.stack.trans restoredStack,
    selectedPost.environment.trans ((restoreFrame.registers .dx (by decide) (by decide)).trans predicatePost.environment),
    selectedPost.bx.trans ((restoreFrame.registers .bx (by decide) (by decide)).trans predicatePost.bx),
    selectedPost.segments.trans restoredSegments,?_,?_,?_,?_,predicatePost.heapOrder,predicatePost.oldHeap⟩
  · exact (congrArg (fun flags => flags.direction) selectedPost.flags).trans
      (restoreFrame.direction.trans predicatePost.direction)
  · exact (congrArg (fun flags => flags.interrupt) selectedPost.flags).trans
      (restoreFrame.interrupt.trans predicatePost.interrupt)
  · exact (congrArg (fun flags => flags.trap) selectedPost.flags).trans
      (restoreFrame.trap.trans predicatePost.trap)
  · intro offset above bounded
    have restoredAbove : (restored.regs .sp).toNat ≤ offset.toNat := by rw [restoredStack]; exact above
    have selectedWord := evcon_selected_caller_word selectedPost restoredSs restoredLower restoredUpper restoredAbove bounded
    have restoredWord : loadWord restored .ss offset = loadWord returned .ss offset := by
      unfold loadWord
      rw [restoreFrame.memory,restoreFrame.segments]
    exact selectedWord.trans (restoredWord.trans (predicatePost.callerWords offset above bounded))

/-- NIL predicate return and the current-tail MOV restore the same original
return slot. The skipped loop is a tail transfer, preserving current semantic
state and predicate Eval's old-heap frame. -/
theorem evcon_skipped_tail_frame {input middle : AssemblyLisp.EvalState} {before returned entry : State}
    {clauses tail : Ptr} (predicatePost : EvconPredicateReturnPost input middle before returned clauses (.atom 0))
    (skipped : EvconSkipPost middle returned entry tail) : EvalTailFrame input middle before entry := by
  have stack : entry.regs .sp = before.regs .sp := by
    rw [skipped.stack,predicatePost.stack]
    exact evcon_compose_sub_add _ _
  refine ⟨skipped.representation,skipped.code,stack,
    (skipped.registers .dx (by decide) (by decide)).trans predicatePost.environment,
    (skipped.registers .bx (by decide) (by decide)).trans predicatePost.bx,
    skipped.segments.trans predicatePost.segments,skipped.direction.trans predicatePost.direction,
    skipped.interrupt.trans predicatePost.interrupt,skipped.trap.trans predicatePost.trap,
    ?_,predicatePost.heapOrder,predicatePost.oldHeap⟩
  intro offset above bounded
  have loopWord : loadWord entry .ss offset = loadWord returned .ss offset := by
    unfold loadWord
    rw [skipped.memory,skipped.segments]
  exact loopWord.trans (predicatePost.callerWords offset above bounded)

/-- Conditional selected-case result composition for the simultaneous machine
induction. Predicate and body callee posts must both be genuinely proved;
this lemma derives the original Evcon result/return/frame contract from them. -/
theorem evcon_selected_procedure_compose {input middle output : AssemblyLisp.EvalState}
    {before returned entry out : State} {clauses predicate currentClause bodyTail body result : Ptr}
    (predicatePost : EvconPredicateReturnPost input middle before returned clauses predicate)
    (bodyEntry : EvconBodyContinuationPost middle returned entry currentClause bodyTail body)
    (bodyCallee : EvalProcedurePost middle output entry out result)
    (ss : before.segments .ss = 0x7c0) (lower : 514 ≤ (before.regs .sp).toNat)
    (upper : (before.regs .sp).toNat+1 < 32768) : EvalProcedurePost input output before out result :=
  eval_tail_post_compose (evcon_selected_tail_frame predicatePost bodyEntry ss lower upper) bodyCallee upper

/-- Conditional skipped-case result composition. The remainder Evcon post is
another recursive-induction obligation; no loop result is a machine premise
of the top-level evaluator conformance theorem. -/
theorem evcon_skipped_procedure_compose {input middle output : AssemblyLisp.EvalState}
    {before returned entry out : State} {clauses tail result : Ptr}
    (predicatePost : EvconPredicateReturnPost input middle before returned clauses (.atom 0))
    (skipped : EvconSkipPost middle returned entry tail)
    (remainder : EvalProcedurePost middle output entry out result)
    (upper : (before.regs .sp).toNat+1 < 32768) : EvalProcedurePost input output before out result :=
  eval_tail_post_compose (evcon_skipped_tail_frame predicatePost skipped) remainder upper

end SectorLisp.X86

#print axioms SectorLisp.X86.evcon_selected_caller_word
#print axioms SectorLisp.X86.evcon_selected_tail_frame
#print axioms SectorLisp.X86.evcon_skipped_tail_frame
#print axioms SectorLisp.X86.evcon_selected_procedure_compose
#print axioms SectorLisp.X86.evcon_skipped_procedure_compose
