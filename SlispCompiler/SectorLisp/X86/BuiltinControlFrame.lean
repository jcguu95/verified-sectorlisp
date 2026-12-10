import SectorLisp.X86.BuiltinApplyFrame

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

/-- Compose two genuinely proved register/memory/control frames. -/
theorem builtin_control_frame_trans {before middle out : State}
    (first : PairlisControlFrame before middle) (second : PairlisControlFrame middle out) : PairlisControlFrame before out :=
  ⟨second.memory.trans first.memory,second.segments.trans first.segments,second.registers.trans first.registers,
    second.direction.trans first.direction,second.interrupt.trans first.interrupt,second.trap.trans first.trap⟩

theorem builtin_control_eval_memory {semantic : AssemblyLisp.EvalState} {before out : State}
    (rep : EvalMemoryRep semantic before) (frame : PairlisControlFrame before out) : EvalMemoryRep semantic out := by
  refine ⟨?_,?_,(congrFun frame.registers .bp).trans rep.cache⟩
  · refine ⟨(congrFun frame.segments .ds).trans rep.heap.ds,rep.heap.capacity,
      (congrFun frame.registers .cx).trans rep.heap.frontier,rep.heap.domain,rep.heap.children,?_⟩
    intro address car cdr found
    simpa [MachineCell,loadWord,frame.memory,frame.segments] using rep.heap.encoded address car cdr found
  · intro symbol car cdr found
    simpa [MachineCell,loadWord,frame.memory,frame.segments] using rep.atomic symbol car cdr found

/-- Only a proved actual frame supplies this tail-transfer contract. Status
flags may change; DF/IF/TF and the real caller return slot are preserved. -/
theorem builtin_control_apply_tail_frame {semantic : AssemblyLisp.EvalState} {before out : State}
    (rep : EvalMemoryRep semantic before) (code : RuntimeCodeLoaded before) (frame : PairlisControlFrame before out) :
    ApplyTailFrame semantic semantic before out := by
  refine ⟨builtin_control_eval_memory rep frame,?_,congrFun frame.registers .sp,congrFun frame.registers .bx,
    frame.segments,frame.direction,frame.interrupt,frame.trap,?_,Nat.le_refl _,?_⟩
  · intro i bound
    simpa [frame.memory,frame.segments] using code i bound
  · intro offset above bounded
    unfold loadWord
    rw [frame.memory,frame.segments]
  · intro address old
    rfl

end SectorLisp.X86

#print axioms SectorLisp.X86.builtin_control_frame_trans
#print axioms SectorLisp.X86.builtin_control_eval_memory
#print axioms SectorLisp.X86.builtin_control_apply_tail_frame
