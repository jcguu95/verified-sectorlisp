import SectorLisp.X86.ResolveAssoc
import SectorLisp.X86.ResolveDispatch

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 20000000

/-- A resolved function and the original arguments at actual Apply334. The
entry does not assert a result for the subsequent recursive Apply. -/
structure ResolvedApplyEntry (semantic : AssemblyLisp.EvalState) (before out : State) (function : Ptr) : Prop where
  tail : ApplyTailFrame semantic semantic before out
  entry : out.ip = 334
  functionWord : out.regs .ax = encodePtr function
  functionBound : PtrInHeap semantic.data.next function
  arguments : out.regs .si = before.regs .si
  environment : out.regs .dx = before.regs .dx

theorem resolved_entry_of_assoc {semantic : AssemblyLisp.EvalState} {before out : State} {function : Ptr}
    (post : ResolveAssocPost semantic before out function) : ResolvedApplyEntry semantic before out function :=
  ⟨post.tail,post.entry,post.functionWord,post.functionBound,post.arguments,post.environment⟩

/-- A genuinely read-only prefix transports the resolved entry to its original
caller. All source caller words survive, even though arithmetic flags change. -/
theorem resolved_entry_transport {semantic : AssemblyLisp.EvalState} {before middle out : State} {function : Ptr}
    (frame : PairlisControlFrame before middle) (post : ResolvedApplyEntry semantic middle out function) :
    ResolvedApplyEntry semantic before out function := by
  have tail : ApplyTailFrame semantic semantic before out := by
    refine ⟨post.tail.representation,post.tail.code,
      post.tail.stack.trans (congrFun frame.registers .sp),
      post.tail.bx.trans (congrFun frame.registers .bx),post.tail.segments.trans frame.segments,
      post.tail.direction.trans frame.direction,post.tail.interrupt.trans frame.interrupt,
      post.tail.trap.trans frame.trap,?_,post.tail.heapOrder,post.tail.oldHeap⟩
    intro offset above bounded
    have middleAbove : (middle.regs .sp).toNat ≤ offset.toNat := by
      rw [congrFun frame.registers .sp]
      exact above
    have same : loadWord middle .ss offset = loadWord before .ss offset := by
      unfold loadWord
      rw [frame.memory,frame.segments]
    exact (post.tail.callerWords offset middleAbove bounded).trans same
  exact ⟨tail,post.entry,post.functionWord,post.functionBound,
    post.arguments.trans (congrFun frame.registers .si),
    post.environment.trans (congrFun frame.registers .dx)⟩

/-- A complete, genuine recursive Apply post supplies the result; only the
already proved caller frame is transported here. -/
theorem resolved_entry_apply_post {input output : AssemblyLisp.EvalState} {before entry out : State}
    {function result : Ptr} (setup : ResolvedApplyEntry input before entry function)
    (callee : ApplyProcedurePost input output entry out result)
    (upper : (before.regs .sp).toNat+1 < 32768) : ApplyProcedurePost input output before out result :=
  apply_tail_apply_post_compose setup.tail callee upper

end SectorLisp.X86

#print axioms SectorLisp.X86.resolved_entry_of_assoc
#print axioms SectorLisp.X86.resolved_entry_transport
#print axioms SectorLisp.X86.resolved_entry_apply_post
