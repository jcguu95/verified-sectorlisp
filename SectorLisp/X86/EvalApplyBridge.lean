import SectorLisp.X86.EvalEvlisBridge
import SectorLisp.X86.ApplyProcedurePost
import SectorLisp.X86.EvalGcProcedurePost

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 20000000

private theorem apply_bridge_decrement (value : Word) (lower : 2 ≤ value.toNat) :
    (value-2).toNat = value.toNat-2 :=
  word_decrement_toNat value 2 lower

private theorem apply_bridge_sub_add (word : Word) : word-2+2=word := by
  apply BitVec.eq_of_toNat_eq
  have bound := word.isLt
  simp only [BitVec.toNat_add,BitVec.toNat_sub]
  omega

/-- A proved actual Evlis return and Apply return establish GC's input frame.
The callee may have changed DX; the original environment is its preserved stack
word. Neither arbitrary Evlis nor arbitrary Apply conformance is asserted here. -/
theorem eval_application_apply_return_bridge {input middle current : AssemblyLisp.EvalState}
    {before returned out : State} {function values environment result : Ptr}
    (first : EvalApplicationEvlisReturnPost input middle before returned function values environment)
    (setup : EvalApplyPre middle returned (evalApplyPrep3 returned) function values environment input.data.next)
    (callee : ApplyProcedurePost middle current (evalApplyPrep3 returned) out result)
    (environmentWord : before.regs .dx = encodePtr environment)
    (environmentBound : PtrInHeap input.data.next environment)
    (ss : before.segments .ss = 0x7c0)
    (lower : 520 ≤ (before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1 < 32768) :
    EvalApplicationGcPre input current before out result environment := by
  have offset1 := apply_bridge_decrement (before.regs .sp) (by omega)
  have offset2 := apply_bridge_decrement (before.regs .sp-2) (by rw [offset1]; omega)
  have offset3 := apply_bridge_decrement (before.regs .sp-2-2) (by rw [offset2,offset1]; omega)
  have returnedNat : (returned.regs .sp).toNat = (before.regs .sp).toNat-6 := by
    rw [first.stack,offset3,offset2,offset1]
    omega
  have calledNat : ((evalApplyPrep3 returned).regs .sp).toNat = (before.regs .sp).toNat-6 := by
    rw [setup.stack]
    exact returnedNat
  have returnedSs : returned.segments .ss = 0x7c0 := (congrFun first.segments .ss).trans ss
  have callMarkNat : ((evalApplyPrep3 returned).regs .sp+2).toNat = (before.regs .sp).toNat-4 := by
    rw [setup.stack,first.stack,apply_bridge_sub_add,offset2,offset1]
    omega
  have callEnvironmentNat : ((evalApplyPrep3 returned).regs .sp+4).toNat = (before.regs .sp).toNat-2 := by
    rw [setup.stack,first.stack,show (4 : Word)=2+2 from by decide,← BitVec.add_assoc,
      apply_bridge_sub_add,apply_bridge_sub_add,offset1]
  have stack : out.regs .sp = before.regs .sp-2-2 := by
    rw [callee.stack,setup.stack,first.stack,apply_bridge_sub_add]
  have markWord : loadWord out .ss (out.regs .sp) = encodeCell input.data.next := by
    rw [callee.stack]
    exact (callee.callerWords ((evalApplyPrep3 returned).regs .sp+2)
      (by rw [calledNat,callMarkNat]; omega) (by rw [callMarkNat]; omega)).trans setup.savedMark
  have environmentSlot : loadWord out .ss (out.regs .sp+BitVec.ofNat 16 2) = encodePtr environment := by
    have two : (2 : Word) = BitVec.ofNat 16 2 := by decide
    have four : (4 : Word) = 2+2 := by decide
    rw [callee.stack,← two,BitVec.add_assoc,← four]
    exact (callee.callerWords ((evalApplyPrep3 returned).regs .sp+4)
      (by rw [calledNat,callEnvironmentNat]; omega) (by rw [callEnvironmentNat]; omega)).trans setup.savedEnvironment
  have callerWords : ∀ offset : Word, (before.regs .sp).toNat ≤ offset.toNat →
      offset.toNat+1 < 32768 → loadWord out .ss offset = loadWord before .ss offset := by
    intro offset above bounded
    have calledAbove : ((evalApplyPrep3 returned).regs .sp).toNat ≤ offset.toNat := by rw [calledNat]; omega
    have returnedAbove : (returned.regs .sp).toNat+2 ≤ offset.toNat := by rw [returnedNat]; omega
    have callWord := callee.callerWords offset calledAbove bounded
    have prepareWord := eval_apply_prep_caller_word first.entry returnedSs
      (by rw [returnedNat]; omega) (by rw [returnedNat]; omega) returnedAbove bounded
    exact callWord.trans (prepareWord.trans (first.callerWords offset above bounded))
  have originalReturn : loadWord out .ss (out.regs .sp+BitVec.ofNat 16 4) = loadWord before .ss (before.regs .sp) := by
    have four : (4 : Word) = BitVec.ofNat 16 4 := by decide
    rw [stack,← four,show (4 : Word)=2+2 from by decide,← BitVec.add_assoc,
      apply_bridge_sub_add,apply_bridge_sub_add]
    exact callerWords (before.regs .sp) (Nat.le_refl _) upper
  refine ⟨callee.representation,callee.code,callee.returned.trans setup.returnWord,callee.resultWord,callee.resultBound,
    markWord,environmentSlot,originalReturn,environmentWord,environmentBound,stack,
    callee.bx.trans (setup.bx.trans first.bx),callee.segments.trans (setup.segments.trans first.segments),
    ?_,?_,?_,callerWords,Nat.le_trans first.heapOrder callee.heapOrder,?_⟩
  · exact callee.direction.trans ((congrArg (fun flags => flags.direction) setup.flags).trans first.direction)
  · exact callee.interrupt.trans ((congrArg (fun flags => flags.interrupt) setup.flags).trans first.interrupt)
  · exact callee.trap.trans ((congrArg (fun flags => flags.trap) setup.flags).trans first.trap)
  · intro address old
    exact (callee.oldHeap address (Nat.lt_of_lt_of_le old first.heapOrder)).trans (first.oldHeap address old)

end SectorLisp.X86

#print axioms SectorLisp.X86.eval_application_apply_return_bridge
