import SectorLisp.X86.EvlisRemainder

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 20000000

private theorem evlis_compose_sub_add (word : Word) : word-2+2=word := by
  apply BitVec.eq_of_toNat_eq
  have bound := word.isLt
  simp only [BitVec.toNat_add,BitVec.toNat_sub]
  omega

/-- Conditional assembly Evlis nonempty composition. Actual head and remainder
callee posts, followed by the actual Cons post, imply the whole original
procedure return. Neither callee post is asserted here for arbitrary Eval/Evlis. -/
theorem evlis_nonempty_procedure_post {input middle final : AssemblyLisp.EvalState}
    {before headReturned remainderReturned out : State} {tail headValue tailValues : Ptr}
    (headPost : EvlisHeadReturnPost input middle before headReturned tail headValue)
    (remainderPost : EvlisRemainderReturnPost middle final headReturned remainderReturned headValue tailValues)
    (consPost : EvlisConsPost final remainderReturned out headValue tailValues)
    (lower : 516 ≤ (before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1 < 32768) :
    EvlisProcedurePost input (AssemblyLisp.alloc final headValue tailValues) before out (.cell final.data.next) := by
  have headNat : (headReturned.regs .sp).toNat = (before.regs .sp).toNat-2 := by
    rw [headPost.stack]
    exact word_decrement_toNat (before.regs .sp) 2 (by omega)
  have remainderStack : remainderReturned.regs .sp = before.regs .sp-2 :=
    remainderPost.stack.trans headPost.stack
  have remainderNat : (remainderReturned.regs .sp).toNat = (before.regs .sp).toNat-2 := by
    rw [remainderPost.stack]
    exact headNat
  have callerWords : ∀ offset : Word, (before.regs .sp).toNat ≤ offset.toNat →
      offset.toNat+1 < 32768 → loadWord out .ss offset = loadWord before .ss offset := by
    intro offset above bounded
    have headAbove : (headReturned.regs .sp).toNat+2 ≤ offset.toNat := by rw [headNat]; omega
    have remainderAbove : (remainderReturned.regs .sp).toNat+2 ≤ offset.toNat := by rw [remainderNat]; omega
    exact (consPost.callerWords offset remainderAbove bounded).trans
      ((remainderPost.callerWords offset headAbove bounded).trans (headPost.callerWords offset above bounded))
  have returned : out.ip = loadWord before .ss (before.regs .sp) := by
    have originalAbove : (headReturned.regs .sp).toNat+2 ≤ (before.regs .sp).toNat := by rw [headNat]; omega
    have remainderWord := remainderPost.callerWords (before.regs .sp) originalAbove upper
    have originalWord := headPost.callerWords (before.regs .sp) (Nat.le_refl _) upper
    rw [consPost.returned,remainderStack,evlis_compose_sub_add]
    exact remainderWord.trans originalWord
  have stack : out.regs .sp = before.regs .sp+2 := by
    rw [consPost.stack,remainderStack,show (4 : Word)=2+2 from by decide,← BitVec.add_assoc,evlis_compose_sub_add]
  refine ⟨consPost.representation,consPost.code,consPost.resultWord,consPost.resultBound,returned,stack,
    consPost.environment.trans (remainderPost.environment.trans headPost.environment),
    consPost.bx.trans (remainderPost.bx.trans headPost.bx),
    consPost.segments.trans (remainderPost.segments.trans headPost.segments),?_,?_,?_,callerWords,?_,?_⟩
  · exact (congrArg (fun flags => flags.direction) consPost.flags).trans
      (remainderPost.direction.trans headPost.direction)
  · exact (congrArg (fun flags => flags.interrupt) consPost.flags).trans
      (remainderPost.interrupt.trans headPost.interrupt)
  · exact (congrArg (fun flags => flags.trap) consPost.flags).trans
      (remainderPost.trap.trans headPost.trap)
  · change input.data.next ≤ final.data.next+1
    have headOrder := headPost.heapOrder
    have remainderOrder := remainderPost.heapOrder
    omega
  · intro address old
    have headOrder := headPost.heapOrder
    have remainderOrder := remainderPost.heapOrder
    exact (consPost.oldHeap address (by omega)).trans
      ((remainderPost.oldHeap address (by omega)).trans (headPost.oldHeap address old))

end SectorLisp.X86

#print axioms SectorLisp.X86.evlis_nonempty_procedure_post
