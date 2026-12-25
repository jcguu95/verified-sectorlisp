import SectorLisp.X86.GetListHeadReturnBridge

namespace SectorLisp.X86

/-- A final Cons return relative to PUSH298 transports to the original
nonempty branch295 caller through the derived head return frame. In particular,
its return word is proved equal to the original caller word, not supplied as a
desired IP. This permits nested heads that update CX and extend the heap. -/
theorem get_list_cons_branch_post {input headState output : AssemblyReader.ReaderState}
    {before headReturn out : State} {headWorld after : BiosWorld} {head value : Ptr}
    (headFrame : GetListHeadReturnPost headState before headReturn headWorld head)
    (post : ReaderProcedurePost headState output headReturn out after value)
    (upper : (before.regs .sp).toNat+1<32768) :
    ReaderProcedurePost input output before out after value := by
  have returnWord : loadWord headReturn .ss (headReturn.regs .sp)=loadWord before .ss (before.regs .sp) := by
    rw [headFrame.stack]
    exact headFrame.caller (before.regs .sp) (Nat.le_refl _) upper
  have stack : out.regs .sp=before.regs .sp+2 := by rw [post.stack,headFrame.stack]
  have caller : ∀ offset : Word, (before.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
      loadWord out .ss offset=loadWord before .ss offset := by
    intro offset above bounded
    exact (post.caller offset (by rw [headFrame.stack]; exact above) bounded).trans
      (headFrame.caller offset above bounded)
  exact ⟨post.representation,post.code,post.result,post.resultBound,post.returned.trans returnWord,
    stack,post.segments.trans headFrame.segments,post.direction.trans headFrame.direction,
    post.interrupt.trans headFrame.interrupt,post.trap.trans headFrame.trap,caller,
    post.bx.trans headFrame.bx⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_list_cons_branch_post
