import SectorLisp.X86.EvlisHeadBridge
import SectorLisp.X86.EvlisCons

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 20000000

/-- Evlis has the same register/heap/caller frame target as Eval. This alias
asserts no recursive execution; its realization remains an induction obligation. -/
abbrev EvlisProcedurePost (input output : AssemblyLisp.EvalState) (before out : State) (result : Ptr) :=
  EvalProcedurePost input output before out result

private theorem evlis_remainder_sub_add (word : Word) : word-2+2=word := by
  apply BitVec.eq_of_toNat_eq
  have bound := word.isLt
  simp only [BitVec.toNat_add,BitVec.toNat_sub]
  omega

/-- The setup writes only below the first original caller word at beforeSP+2. -/
theorem evlis_tail_prep_caller_word {st : State} (entry : st.ip = 234) (ss : st.segments .ss = 0x7c0)
    (lower : 514 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+3 < 32768) {offset : Word}
    (above : (st.regs .sp).toNat+2 ≤ offset.toNat) (bounded : offset.toNat+1 < 32768) :
    loadWord (evlisTailPrep3 st) .ss offset = loadWord st .ss offset := by
  have point : (physical (st.segments .ss) offset).toNat = 31744+offset.toNat := by rw [ss,physical_boot_toNat]
  have next : (physical (st.segments .ss) offset+1).toNat = 31744+offset.toNat+1 := by
    rw [address_next_toNat (by rw [point]; omega),point]
  have first := evlis_tail_prep_byte_frame entry ss lower upper (address := physical (st.segments .ss) offset)
    (Or.inr (by rw [point]; omega))
  have second := evlis_tail_prep_byte_frame entry ss lower upper (address := physical (st.segments .ss) offset+1)
    (Or.inr (by rw [next]; omega))
  unfold loadWord read16
  rw [(evlis_tail_prep_frame st).2.2.2.2.2.2.1,first,second]

structure EvlisRemainderReturnPost (input output : AssemblyLisp.EvalState) (before out : State)
    (headValue tailValues : Ptr) : Prop where
  representation : EvalMemoryRep output out
  code : RuntimeCodeLoaded out
  entry : out.ip = 239
  resultWord : out.regs .ax = encodePtr tailValues
  resultBound : PtrInHeap output.data.next tailValues
  savedHead : loadWord out .ss (out.regs .sp) = encodePtr headValue
  headBound : PtrInHeap output.data.next headValue
  stack : out.regs .sp = before.regs .sp
  environment : out.regs .dx = before.regs .dx
  bx : out.regs .bx = before.regs .bx
  segments : out.segments = before.segments
  direction : out.flags.direction = before.flags.direction
  interrupt : out.flags.interrupt = before.flags.interrupt
  trap : out.flags.trap = before.flags.trap
  callerWords : ∀ offset : Word, (before.regs .sp).toNat+2 ≤ offset.toNat →
    offset.toNat+1 < 32768 → loadWord out .ss offset = loadWord before .ss offset
  heapOrder : input.data.next ≤ output.data.next
  oldHeap : OldAgree input.data.heap output.data.heap input.data.next

/-- A proved recursive Evlis callee post preserves the saved head result and
returns to xCons239. The callee itself must be proved by the recursive induction. -/
theorem evlis_remainder_return_bridge {input output : AssemblyLisp.EvalState} {before out : State}
    {tail headValue tailValues : Ptr}
    (setup : EvlisTailPre input before (evlisTailPrep3 before) tail headValue)
    (callee : EvlisProcedurePost input output (evlisTailPrep3 before) out tailValues)
    (entry : before.ip = 234) (ss : before.segments .ss = 0x7c0)
    (lower : 514 ≤ (before.regs .sp).toNat) (upper : (before.regs .sp).toNat+3 < 32768) :
    EvlisRemainderReturnPost input output before out headValue tailValues := by
  have calledNat : ((evlisTailPrep3 before).regs .sp).toNat = (before.regs .sp).toNat-2 := by
    rw [setup.stack]
    exact word_decrement_toNat (before.regs .sp) 2 (by omega)
  have stack : out.regs .sp = before.regs .sp := by
    rw [callee.stack,setup.stack,evlis_remainder_sub_add]
  have saved : loadWord out .ss (out.regs .sp) = encodePtr headValue := by
    rw [stack]
    have frame := callee.callerWords (before.regs .sp)
      (by rw [calledNat]; omega) (by omega)
    exact frame.trans setup.savedHead
  refine ⟨callee.representation,callee.code,callee.returned.trans setup.returnWord,
    callee.resultWord,callee.resultBound,saved,ptrInHeap_mono callee.heapOrder setup.headBound,stack,
    callee.environment.trans setup.environment,callee.bx.trans setup.bx,callee.segments.trans setup.segments,
    ?_,?_,?_,?_,callee.heapOrder,callee.oldHeap⟩
  · exact callee.direction.trans (congrArg (fun flags => flags.direction) setup.flags)
  · exact callee.interrupt.trans (congrArg (fun flags => flags.interrupt) setup.flags)
  · exact callee.trap.trans (congrArg (fun flags => flags.trap) setup.flags)
  · intro offset above bounded
    have calledAbove : ((evlisTailPrep3 before).regs .sp).toNat ≤ offset.toNat := by rw [calledNat]; omega
    exact (callee.callerWords offset calledAbove bounded).trans
      (evlis_tail_prep_caller_word entry ss lower upper above bounded)

/-- The derived recursive return feeds the actual POP/Cons suffix. No saved
head pointer or list allocation is inferred from semantic evaluation alone. -/
theorem evlis_remainder_to_cons {input output : AssemblyLisp.EvalState} {before returned : State}
    {tail headValue tailValues : Ptr}
    (setup : EvlisTailPre input before (evlisTailPrep3 before) tail headValue)
    (callee : EvlisProcedurePost input output (evlisTailPrep3 before) returned tailValues)
    (entry : before.ip = 234) (bx : before.regs .bx = 2)
    (cs : before.segments .cs = 0x7c0) (ss : before.segments .ss = 0x7c0)
    (lower : 514 ≤ (before.regs .sp).toNat) (upper : (before.regs .sp).toNat+3 < 32768)
    (room : output.data.next+1 < 8192) :
    FullCore.Steps 7 returned (evlisCons returned) ∧ ArchitectureCore.Steps 7 returned (evlisCons returned) ∧
      EvlisConsPost output returned (evlisCons returned) headValue tailValues ∧
      (∀ actual, ArchitectureCore.Steps 7 returned actual → EvlisConsPost output returned actual headValue tailValues) := by
  have post := evlis_remainder_return_bridge setup callee entry ss lower upper
  exact evlis_cons_execution post.representation post.savedHead post.resultWord post.headBound post.resultBound
    post.code post.entry room (post.bx.trans bx) ((congrFun post.segments .cs).trans cs)
    ((congrFun post.segments .ss).trans ss) (by rw [post.stack]; omega) (by rw [post.stack]; omega)

end SectorLisp.X86

#print axioms SectorLisp.X86.evlis_tail_prep_caller_word
#print axioms SectorLisp.X86.evlis_remainder_return_bridge
#print axioms SectorLisp.X86.evlis_remainder_to_cons
