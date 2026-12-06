import SectorLisp.X86.EvalProcedurePost

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- A tail-transfer frame for Eval/Evcon: the original return slot is still
at SP, and all caller words and old heap identities survive. This contract is
not appropriate for arbitrary Apply, which can extend its environment in DX. -/
structure EvalTailFrame (input middle : AssemblyLisp.EvalState) (before entry : State) : Prop where
  representation : EvalMemoryRep middle entry
  code : RuntimeCodeLoaded entry
  stack : entry.regs .sp = before.regs .sp
  environment : entry.regs .dx = before.regs .dx
  bx : entry.regs .bx = before.regs .bx
  segments : entry.segments = before.segments
  direction : entry.flags.direction = before.flags.direction
  interrupt : entry.flags.interrupt = before.flags.interrupt
  trap : entry.flags.trap = before.flags.trap
  callerWords : ∀ offset : Word, (before.regs .sp).toNat ≤ offset.toNat →
    offset.toNat+1 < 32768 → loadWord entry .ss offset = loadWord before .ss offset
  heapOrder : input.data.next ≤ middle.data.next
  oldHeap : OldAgree input.data.heap middle.data.heap input.data.next

/-- A proved tail frame and proved callee post compose to the original return
contract. Both are obligations for the actual recursive-machine induction;
this theorem does not infer either from a semantic derivation alone. -/
theorem eval_tail_post_compose {input middle output : AssemblyLisp.EvalState} {before entry out : State} {result : Ptr}
    (frame : EvalTailFrame input middle before entry)
    (callee : EvalProcedurePost middle output entry out result)
    (stackUpper : (before.regs .sp).toNat+1 < 32768) : EvalProcedurePost input output before out result := by
  have originalReturn : loadWord entry .ss (entry.regs .sp) = loadWord before .ss (before.regs .sp) := by
    rw [frame.stack]
    exact frame.callerWords (before.regs .sp) (Nat.le_refl _) stackUpper
  refine ⟨callee.representation,callee.code,callee.resultWord,callee.resultBound,
    callee.returned.trans originalReturn,?_,callee.environment.trans frame.environment,
    callee.bx.trans frame.bx,callee.segments.trans frame.segments,
    callee.direction.trans frame.direction,callee.interrupt.trans frame.interrupt,
    callee.trap.trans frame.trap,?_,Nat.le_trans frame.heapOrder callee.heapOrder,?_⟩
  · rw [callee.stack,frame.stack]
  · intro offset above bounded
    have entryAbove : (entry.regs .sp).toNat ≤ offset.toNat := by rw [frame.stack]; exact above
    exact (callee.callerWords offset entryAbove bounded).trans (frame.callerWords offset above bounded)
  · intro address old
    have middleOld : address < middle.data.next := Nat.lt_of_lt_of_le old frame.heapOrder
    exact (callee.oldHeap address middleOld).trans (frame.oldHeap address old)

end SectorLisp.X86

#print axioms SectorLisp.X86.eval_tail_post_compose
