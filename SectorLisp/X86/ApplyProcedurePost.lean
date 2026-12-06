import SectorLisp.X86.EvalProcedurePost
import SectorLisp.X86.ApplyBodyEntry

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 20000000

/-- Apply's result frame permits its actual extended environment in DX.
The caller's original environment is saved separately for Eval's final GC.
Defining this target contract asserts no arbitrary Apply conformance. -/
structure ApplyProcedurePost (input output : AssemblyLisp.EvalState) (before out : State) (result : Ptr) : Prop where
  representation : EvalMemoryRep output out
  code : RuntimeCodeLoaded out
  resultWord : out.regs .ax = encodePtr result
  resultBound : PtrInHeap output.data.next result
  returned : out.ip = loadWord before .ss (before.regs .sp)
  stack : out.regs .sp = before.regs .sp+2
  bx : out.regs .bx = before.regs .bx
  segments : out.segments = before.segments
  direction : out.flags.direction = before.flags.direction
  interrupt : out.flags.interrupt = before.flags.interrupt
  trap : out.flags.trap = before.flags.trap
  callerWords : ∀ offset : Word, (before.regs .sp).toNat ≤ offset.toNat →
    offset.toNat+1 < 32768 → loadWord out .ss offset = loadWord before .ss offset
  heapOrder : input.data.next ≤ output.data.next
  oldHeap : OldAgree input.data.heap output.data.heap input.data.next

theorem apply_post_of_eval_post {input output : AssemblyLisp.EvalState} {before out : State} {result : Ptr}
    (post : EvalProcedurePost input output before out result) : ApplyProcedurePost input output before out result :=
  ⟨post.representation,post.code,post.resultWord,post.resultBound,post.returned,post.stack,post.bx,post.segments,
    post.direction,post.interrupt,post.trap,post.callerWords,post.heapOrder,post.oldHeap⟩

/-- Actual anonymous Apply entry frame, allowing Pairlis to change DX. -/
structure ApplyTailFrame (input middle : AssemblyLisp.EvalState) (before entry : State) : Prop where
  representation : EvalMemoryRep middle entry
  code : RuntimeCodeLoaded entry
  stack : entry.regs .sp = before.regs .sp
  bx : entry.regs .bx = before.regs .bx
  segments : entry.segments = before.segments
  direction : entry.flags.direction = before.flags.direction
  interrupt : entry.flags.interrupt = before.flags.interrupt
  trap : entry.flags.trap = before.flags.trap
  callerWords : ∀ offset : Word, (before.regs .sp).toNat ≤ offset.toNat →
    offset.toNat+1 < 32768 → loadWord entry .ss offset = loadWord before .ss offset
  heapOrder : input.data.next ≤ middle.data.next
  oldHeap : OldAgree input.data.heap middle.data.heap input.data.next

/-- A proved body Eval return plus the proved Apply entry frame gives Apply's
original procedure return, without falsely restoring DX before final GC. -/
theorem apply_tail_post_compose {input middle output : AssemblyLisp.EvalState} {before entry out : State} {result : Ptr}
    (frame : ApplyTailFrame input middle before entry)
    (callee : EvalProcedurePost middle output entry out result)
    (upper : (before.regs .sp).toNat+1 < 32768) : ApplyProcedurePost input output before out result := by
  have originalReturn : loadWord entry .ss (entry.regs .sp) = loadWord before .ss (before.regs .sp) := by
    rw [frame.stack]
    exact frame.callerWords (before.regs .sp) (Nat.le_refl _) upper
  refine ⟨callee.representation,callee.code,callee.resultWord,callee.resultBound,callee.returned.trans originalReturn,
    ?_,callee.bx.trans frame.bx,callee.segments.trans frame.segments,callee.direction.trans frame.direction,
    callee.interrupt.trans frame.interrupt,callee.trap.trans frame.trap,?_,Nat.le_trans frame.heapOrder callee.heapOrder,?_⟩
  · rw [callee.stack,frame.stack]
  · intro offset above bounded
    have entryAbove : (entry.regs .sp).toNat ≤ offset.toNat := by rw [frame.stack]; exact above
    exact (callee.callerWords offset entryAbove bounded).trans (frame.callerWords offset above bounded)
  · intro address old
    exact (callee.oldHeap address (Nat.lt_of_lt_of_le old frame.heapOrder)).trans (frame.oldHeap address old)

/-- Actual body-entry posts retain every original caller word. The original
Pairlis semantic allocation relation supplies the old-heap/order proof; the
recursive body Eval result remains a separate machine-induction obligation. -/
theorem apply_body_entry_tail_frame {semantic : AssemblyLisp.EvalState} {before entry : State}
    {data : Lisp.State} {functionTail parameters arguments environment extended bodyTail body : Ptr}
    {names : SymbolNames} {symbolEnd : Nat}
    (post : ApplyBodyEntryPost semantic before entry data functionTail parameters extended bodyTail body names symbolEnd)
    (bindings : AssemblyLisp.Pairlis semantic.data parameters arguments environment data extended) :
    ApplyTailFrame semantic (pairlisFinalState semantic data) before entry := by
  obtain ⟨rep,code,ip,expression,bodyBound,envWord,envBound,stack,bx,segments,direction,interrupt,trap,table,caller⟩ :=
    apply_body_entry_contract post
  obtain ⟨rounds,counted⟩ := AssemblyLisp.pairlis_count_of_semantics bindings
  have heapFrame := AssemblyLisp.pairlis_count_old_frame counted
  exact ⟨rep,code,stack,bx,segments,direction,interrupt,trap,caller,heapFrame.1,heapFrame.2⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.apply_post_of_eval_post
#print axioms SectorLisp.X86.apply_tail_post_compose
#print axioms SectorLisp.X86.apply_body_entry_tail_frame
