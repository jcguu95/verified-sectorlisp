import SectorLisp.X86.ApplyProcedurePost

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

/-- A concrete primitive's proved return frame. This is a target for actual
instruction traces; defining it does not grant arbitrary builtin conformance. -/
structure BuiltinReturnFrame (before out : State) : Prop where
  returned : out.ip = loadWord before .ss (before.regs .sp)
  stack : out.regs .sp = before.regs .sp+2
  memory : out.memory = before.memory
  segments : out.segments = before.segments
  registers : ∀ reg, reg ≠ .ax → reg ≠ .sp → out.regs reg = before.regs reg
  direction : out.flags.direction = before.flags.direction
  interrupt : out.flags.interrupt = before.flags.interrupt
  trap : out.flags.trap = before.flags.trap

/-- A proved read-only primitive frame retains the state-indexed evaluator
heap/atomic/cache relation, even though AX and status flags change. -/
theorem builtin_return_eval_memory {semantic : AssemblyLisp.EvalState} {before out : State}
    (rep : EvalMemoryRep semantic before) (frame : BuiltinReturnFrame before out) : EvalMemoryRep semantic out := by
  refine ⟨?_,?_,(frame.registers .bp (by decide) (by decide)).trans rep.cache⟩
  · refine ⟨(congrFun frame.segments .ds).trans rep.heap.ds,rep.heap.capacity,
      (frame.registers .cx (by decide) (by decide)).trans rep.heap.frontier,rep.heap.domain,rep.heap.children,?_⟩
    intro address car cdr found
    simpa [MachineCell,loadWord,frame.memory,frame.segments] using rep.heap.encoded address car cdr found
  · intro symbol car cdr found
    simpa [MachineCell,loadWord,frame.memory,frame.segments] using rep.atomic symbol car cdr found

/-- The actual frame and independently derived represented result give the
common Apply post. No result word or frame is inferred from semantics alone. -/
theorem builtin_return_apply_post {semantic : AssemblyLisp.EvalState} {before out : State} {result : Ptr}
    (rep : EvalMemoryRep semantic before) (code : RuntimeCodeLoaded before)
    (frame : BuiltinReturnFrame before out) (word : out.regs .ax = encodePtr result)
    (bound : PtrInHeap semantic.data.next result) : ApplyProcedurePost semantic semantic before out result := by
  refine ⟨builtin_return_eval_memory rep frame,?_,word,bound,frame.returned,frame.stack,
    frame.registers .bx (by decide) (by decide),frame.segments,frame.direction,frame.interrupt,frame.trap,?_,Nat.le_refl _,?_⟩
  · intro i bounded
    simpa [frame.memory,frame.segments] using code i bounded
  · intro offset above bounded
    unfold loadWord
    rw [frame.memory,frame.segments]
  · intro address old
    rfl

end SectorLisp.X86

#print axioms SectorLisp.X86.builtin_return_eval_memory
#print axioms SectorLisp.X86.builtin_return_apply_post
