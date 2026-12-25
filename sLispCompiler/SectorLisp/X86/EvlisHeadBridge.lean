import SectorLisp.X86.EvalProcedurePost
import SectorLisp.X86.EvlisFrames
import SectorLisp.X86.EvlisTailFrames

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 20000000

private theorem evlis_head_sub_add (x y : Word) : x-y+y=x := by
  apply BitVec.eq_of_toNat_eq
  have xb := x.isLt
  have yb := y.isLt
  simp only [BitVec.toNat_add,BitVec.toNat_sub]
  omega

/-- Both bytes of every original caller word survive the real head CALL
setup, independently of its value or the future callee behavior. -/
theorem evlis_prep_caller_word {st : State} (entry : st.ip = 227) (ss : st.segments .ss = 0x7c0)
    (lower : 516 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768) {offset : Word}
    (above : (st.regs .sp).toNat ≤ offset.toNat) (bounded : offset.toNat+1 < 32768) :
    loadWord (evlisPrep3 st) .ss offset = loadWord st .ss offset := by
  have point : (physical (st.segments .ss) offset).toNat = 31744+offset.toNat := by rw [ss,physical_boot_toNat]
  have next : (physical (st.segments .ss) offset+1).toNat = 31744+offset.toNat+1 := by
    rw [address_next_toNat (by rw [point]; omega),point]
  have first := evlis_prep_byte_frame entry ss lower upper (address := physical (st.segments .ss) offset)
    (Or.inr (by rw [point]; omega))
  have second := evlis_prep_byte_frame entry ss lower upper (address := physical (st.segments .ss) offset+1)
    (Or.inr (by rw [next]; omega))
  unfold loadWord read16
  rw [(evlis_prep_frame st).2.2.2.2.2.2.1,first,second]

structure EvlisHeadReturnPost (input output : AssemblyLisp.EvalState) (before out : State)
    (tail result : Ptr) : Prop where
  representation : EvalMemoryRep output out
  code : RuntimeCodeLoaded out
  entry : out.ip = 234
  resultWord : out.regs .ax = encodePtr result
  resultBound : PtrInHeap output.data.next result
  savedTail : loadWord out .ss (out.regs .sp) = encodePtr tail
  stack : out.regs .sp = before.regs .sp-2
  environment : out.regs .dx = before.regs .dx
  bx : out.regs .bx = before.regs .bx
  segments : out.segments = before.segments
  direction : out.flags.direction = before.flags.direction
  interrupt : out.flags.interrupt = before.flags.interrupt
  trap : out.flags.trap = before.flags.trap
  callerWords : ∀ offset : Word, (before.regs .sp).toNat ≤ offset.toNat →
    offset.toNat+1 < 32768 → loadWord out .ss offset = loadWord before .ss offset
  tailBound : PtrInHeap output.data.next tail
  heapOrder : input.data.next ≤ output.data.next
  oldHeap : OldAgree input.data.heap output.data.heap input.data.next

/-- Conditional composition for the eventual recursive Eval induction. A
proved common callee post and actual setup post imply the real head return
entry, preserving the original tail word through the caller-word frame.
This lemma alone does not assert that head Eval realizes its post. -/
theorem evlis_head_return_bridge {input output : AssemblyLisp.EvalState} {before out : State}
    {items head tail result : Ptr}
    (setup : EvlisHeadPre input before (evlisPrep3 before) items head tail)
    (callee : EvalProcedurePost input output (evlisPrep3 before) out result)
    (entry : before.ip = 227) (ss : before.segments .ss = 0x7c0)
    (lower : 516 ≤ (before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1 < 32768) :
    EvlisHeadReturnPost input output before out tail result := by
  have firstNat : (before.regs .sp-2).toNat = (before.regs .sp).toNat-2 :=
    word_decrement_toNat (before.regs .sp) 2 (by omega)
  have secondNat : (before.regs .sp-2-2).toNat = (before.regs .sp-2).toNat-2 :=
    word_decrement_toNat (before.regs .sp-2) 2 (by rw [firstNat]; omega)
  have calledNat : ((evlisPrep3 before).regs .sp).toNat = (before.regs .sp).toNat-4 := by
    rw [setup.stack,secondNat,firstNat]
    omega
  have stack : out.regs .sp = before.regs .sp-2 := by
    rw [callee.stack,setup.stack]
    exact evlis_head_sub_add _ _
  have saved : loadWord out .ss (out.regs .sp) = encodePtr tail := by
    rw [stack]
    have frame := callee.callerWords (before.regs .sp-2)
      (by rw [calledNat,firstNat]; omega) (by rw [firstNat]; omega)
    exact frame.trans setup.savedTail
  refine ⟨callee.representation,callee.code,callee.returned.trans setup.returnWord,callee.resultWord,
    callee.resultBound,saved,stack,callee.environment.trans setup.environment,callee.bx.trans setup.bx,
    callee.segments.trans setup.segments,?_,?_,?_,?_,ptrInHeap_mono callee.heapOrder setup.tailBound,callee.heapOrder,callee.oldHeap⟩
  · exact callee.direction.trans (congrArg (fun flags => flags.direction) setup.flags)
  · exact callee.interrupt.trans (congrArg (fun flags => flags.interrupt) setup.flags)
  · exact callee.trap.trans (congrArg (fun flags => flags.trap) setup.flags)
  · intro offset above bounded
    have calledAbove : ((evlisPrep3 before).regs .sp).toNat ≤ offset.toNat := by rw [calledNat]; omega
    exact (callee.callerWords offset calledAbove bounded).trans
      (evlis_prep_caller_word entry ss lower upper above bounded)

/-- A proved head Eval post feeds the three actual tail-call instructions.
The original saved CDR remains the recursive Evlis argument, while its pointer
bound is transported through the actual output heap frontier. -/
theorem evlis_head_to_tail_call {input output : AssemblyLisp.EvalState} {before returned : State}
    {items head tail result : Ptr}
    (setup : EvlisHeadPre input before (evlisPrep3 before) items head tail)
    (callee : EvalProcedurePost input output (evlisPrep3 before) returned result)
    (entry : before.ip = 227) (cs : before.segments .cs = 0x7c0) (ss : before.segments .ss = 0x7c0)
    (lower : 516 ≤ (before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1 < 32768)
    (outputAtomicBelow : ∀ symbol car cdr, output.atomicFields symbol = some (car,cdr) →
      symbol+3 < (before.regs .sp).toNat-4) :
    ArchitectureCore.Steps 3 returned (evlisTailPrep3 returned) ∧
      EvlisTailPre output returned (evlisTailPrep3 returned) tail result ∧
      (∀ actual, ArchitectureCore.Steps 3 returned actual → EvlisTailPre output returned actual tail result) := by
  have post := evlis_head_return_bridge setup callee entry ss lower upper
  have returnedNat : (returned.regs .sp).toNat = (before.regs .sp).toNat-2 := by
    rw [post.stack]
    exact word_decrement_toNat (before.regs .sp) 2 (by omega)
  have returnedLower : 514 ≤ (returned.regs .sp).toNat := by rw [returnedNat]; omega
  have returnedUpper : (returned.regs .sp).toNat+3 < 32768 := by rw [returnedNat]; omega
  have returnedAtomic : ∀ symbol car cdr, output.atomicFields symbol = some (car,cdr) →
      symbol+3 < (returned.regs .sp).toNat-2 := by
    intro symbol car cdr found
    have below := outputAtomicBelow symbol car cdr found
    rw [returnedNat]
    omega
  exact evlis_tail_entry post.representation post.savedTail post.resultWord post.tailBound post.resultBound
    post.code post.entry ((congrFun post.segments .cs).trans cs) ((congrFun post.segments .ss).trans ss)
    returnedLower returnedUpper returnedAtomic

end SectorLisp.X86

#print axioms SectorLisp.X86.evlis_prep_caller_word
#print axioms SectorLisp.X86.evlis_head_return_bridge

#print axioms SectorLisp.X86.evlis_head_to_tail_call
