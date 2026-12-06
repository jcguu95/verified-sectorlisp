import SectorLisp.X86.BuiltinHeader
import SectorLisp.X86.ApplyProcedurePost

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- A genuine Apply tail post composes through a proved actual entry frame.
DX may change in the callee; Eval restores its saved environment during GC. -/
theorem apply_tail_apply_post_compose {input middle output : AssemblyLisp.EvalState} {before entry out : State} {result : Ptr}
    (frame : ApplyTailFrame input middle before entry)
    (callee : ApplyProcedurePost middle output entry out result)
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

/-- The actual TEST/JNS Apply dispatch is read-only and retains the full
state-indexed evaluator representation, for either permitted TEST AF. -/
theorem apply_dispatch_eval_memory {semantic : AssemblyLisp.EvalState} {st : State}
    (rep : EvalMemoryRep semantic st) (auxiliary : Bool) : EvalMemoryRep semantic (applyDispatch auxiliary st) := by
  have frame := apply_dispatch_frame auxiliary st
  refine ⟨?_,?_,(congrFun frame.registers .bp).trans rep.cache⟩
  · refine ⟨(congrFun frame.segments .ds).trans rep.heap.ds,rep.heap.capacity,
      (congrFun frame.registers .cx).trans rep.heap.frontier,rep.heap.domain,rep.heap.children,?_⟩
    intro address car cdr found
    simpa [MachineCell,loadWord,frame.memory,frame.segments] using rep.heap.encoded address car cdr found
  · intro symbol car cdr found
    simpa [MachineCell,loadWord,frame.memory,frame.segments] using rep.atomic symbol car cdr found

theorem apply_dispatch_tail_frame {semantic : AssemblyLisp.EvalState} {st : State}
    (rep : EvalMemoryRep semantic st) (code : RuntimeCodeLoaded st) (auxiliary : Bool) :
    ApplyTailFrame semantic semantic st (applyDispatch auxiliary st) := by
  have frame := apply_dispatch_frame auxiliary st
  refine ⟨apply_dispatch_eval_memory rep auxiliary,?_,congrFun frame.registers .sp,congrFun frame.registers .bx,
    frame.segments,frame.direction,frame.interrupt,frame.trap,?_,Nat.le_refl _,?_⟩
  · intro i bounded
    simpa [frame.memory,frame.segments] using code i bounded
  · intro offset above bounded
    unfold loadWord
    rw [frame.memory,frame.segments]
  · intro address old
    rfl

/-- Every represented atom is in the actual unsigned low-word interval; its
TEST SF forces JNS to Builtin251, independently of AF. -/
theorem apply_atom_dispatch_ip {st : State} {symbol : Nat} (word : st.regs .ax = encodePtr (.atom symbol))
    (bound : symbol < 32768) (entry : st.ip = 334) (auxiliary : Bool) : (applyDispatch auxiliary st).ip = 251 := by
  have below : (st.regs .ax).toNat < 32768 := by
    rw [word]
    simp only [encodePtr,BitVec.toNat_ofNat]
    omega
  have sign : (applyTest auxiliary st).flags.sign = false := (apply_test_flags auxiliary st).2.mpr below
  rw [apply_dispatch_ip auxiliary entry,sign]
  rfl

/-- The actual builtin header changes DI only and retains the original return
slot. This frame can compose every genuinely proved builtin tail post. -/
theorem builtin_header_apply_tail_frame {semantic : AssemblyLisp.EvalState} {st : State}
    (repOut : EvalMemoryRep semantic (builtinHeader4 st)) (code : RuntimeCodeLoaded st) :
    ApplyTailFrame semantic semantic st (builtinHeader4 st) := by
  have frame := builtin_header_frame st
  refine ⟨repOut,?_,frame.registers .sp (by decide),frame.registers .bx (by decide),
    frame.segments,frame.direction,frame.interrupt,frame.trap,?_,Nat.le_refl _,?_⟩
  · intro i bounded
    simpa [frame.memory,frame.segments] using code i bounded
  · intro offset above bounded
    unfold loadWord
    rw [frame.memory,frame.segments]
  · intro address old
    rfl

end SectorLisp.X86

#print axioms SectorLisp.X86.apply_tail_apply_post_compose
#print axioms SectorLisp.X86.apply_dispatch_eval_memory
#print axioms SectorLisp.X86.apply_dispatch_tail_frame
#print axioms SectorLisp.X86.apply_atom_dispatch_ip
#print axioms SectorLisp.X86.builtin_header_apply_tail_frame
