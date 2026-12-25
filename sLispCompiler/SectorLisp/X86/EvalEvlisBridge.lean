import SectorLisp.X86.EvalApplyFrames
import SectorLisp.X86.EvlisRemainder

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 20000000

private theorem application_bridge_decrement (value : Word) (lower : 2 ≤ value.toNat) :
    (value-2).toNat = value.toNat-2 :=
  word_decrement_toNat value 2 lower

private theorem application_sub_add (word : Word) : word-2+2=word := by
  apply BitVec.eq_of_toNat_eq
  have bound := word.isLt
  simp only [BitVec.toNat_add,BitVec.toNat_sub]
  omega

/-- Original caller words survive all four general-application setup stores. -/
theorem eval_application_prep_caller_word {st : State} (entry : st.ip = 429) (ss : st.segments .ss = 0x7c0)
    (lower : 520 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768) {offset : Word}
    (above : (st.regs .sp).toNat ≤ offset.toNat) (bounded : offset.toNat+1 < 32768) :
    loadWord (evalApplicationPrep4 st) .ss offset = loadWord st .ss offset := by
  rcases eval_application_prep_frame st with ⟨sp,di,dx,cx,bx,bp,segments,flags⟩
  have point : (physical (st.segments .ss) offset).toNat = 31744+offset.toNat := by rw [ss,physical_boot_toNat]
  have next : (physical (st.segments .ss) offset+1).toNat = 31744+offset.toNat+1 := by
    rw [address_next_toNat (by rw [point]; omega),point]
  have first := eval_application_prep_byte_frame entry ss lower upper (address := physical (st.segments .ss) offset)
    (Or.inr (by rw [point]; omega))
  have second := eval_application_prep_byte_frame entry ss lower upper (address := physical (st.segments .ss) offset+1)
    (Or.inr (by rw [next]; omega))
  unfold loadWord read16
  rw [segments,first,second]

structure EvalApplicationEvlisReturnPost (input output : AssemblyLisp.EvalState) (before out : State)
    (function values environment : Ptr) : Prop where
  representation : EvalMemoryRep output out
  code : RuntimeCodeLoaded out
  entry : out.ip = 435
  valuesWord : out.regs .ax = encodePtr values
  valuesBound : PtrInHeap output.data.next values
  functionBound : PtrInHeap output.data.next function
  environmentBound : PtrInHeap output.data.next environment
  savedFunction : loadWord out .ss (out.regs .sp) = encodePtr function
  savedMark : loadWord out .ss (out.regs .sp+2) = encodeCell input.data.next
  savedEnvironment : loadWord out .ss (out.regs .sp+4) = encodePtr environment
  stack : out.regs .sp = before.regs .sp-2-2-2
  environmentWord : out.regs .dx = encodePtr environment
  bx : out.regs .bx = before.regs .bx
  segments : out.segments = before.segments
  direction : out.flags.direction = before.flags.direction
  interrupt : out.flags.interrupt = before.flags.interrupt
  trap : out.flags.trap = before.flags.trap
  callerWords : ∀ offset : Word, (before.regs .sp).toNat ≤ offset.toNat →
    offset.toNat+1 < 32768 → loadWord out .ss offset = loadWord before .ss offset
  heapOrder : input.data.next ≤ output.data.next
  oldHeap : OldAgree input.data.heap output.data.heap input.data.next

/-- A proved actual Evlis callee post transports all three saved values into
its real return state. This is conditional induction plumbing; arbitrary Evlis
execution is not assumed to realize the post. -/
theorem eval_application_evlis_return_bridge {input output : AssemblyLisp.EvalState} {before out : State}
    {function arguments values environment : Ptr}
    (setup : EvalApplicationEvlisPre input before (evalApplicationPrep4 before) function arguments environment)
    (callee : EvlisProcedurePost input output (evalApplicationPrep4 before) out values)
    (environmentWord : before.regs .dx = encodePtr environment)
    (entry : before.ip = 429) (ss : before.segments .ss = 0x7c0)
    (lower : 520 ≤ (before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1 < 32768) :
    EvalApplicationEvlisReturnPost input output before out function values environment := by
  have first := application_bridge_decrement (before.regs .sp) (by omega)
  have second := application_bridge_decrement (before.regs .sp-2) (by rw [first]; omega)
  have third := application_bridge_decrement (before.regs .sp-2-2) (by rw [second,first]; omega)
  have fourth := application_bridge_decrement (before.regs .sp-2-2-2) (by rw [third,second,first]; omega)
  have calledNat : ((evalApplicationPrep4 before).regs .sp).toNat = (before.regs .sp).toNat-8 := by
    rw [setup.stack,fourth,third,second,first]
    omega
  have stack : out.regs .sp = before.regs .sp-2-2-2 := by
    rw [callee.stack,setup.stack,application_sub_add]
  have functionWord : loadWord out .ss (out.regs .sp) = encodePtr function := by
    rw [stack]
    exact (callee.callerWords (before.regs .sp-2-2-2)
      (by rw [calledNat,third,second,first]; omega) (by rw [third,second,first]; omega)).trans setup.savedFunction
  have markWord : loadWord out .ss (out.regs .sp+2) = encodeCell input.data.next := by
    rw [stack,application_sub_add]
    exact (callee.callerWords (before.regs .sp-2-2)
      (by rw [calledNat,second,first]; omega) (by rw [second,first]; omega)).trans setup.savedMark
  have envWord : loadWord out .ss (out.regs .sp+4) = encodePtr environment := by
    rw [stack,show (4 : Word)=2+2 from by decide,← BitVec.add_assoc,application_sub_add,application_sub_add]
    exact (callee.callerWords (before.regs .sp-2)
      (by rw [calledNat,first]; omega) (by rw [first]; omega)).trans setup.savedEnvironment
  refine ⟨callee.representation,callee.code,callee.returned.trans setup.returnWord,callee.resultWord,
    callee.resultBound,ptrInHeap_mono callee.heapOrder setup.functionBound,
    ptrInHeap_mono callee.heapOrder setup.environmentBound,functionWord,markWord,envWord,stack,
    callee.environment.trans (setup.environment.trans environmentWord),callee.bx.trans setup.bx,
    callee.segments.trans setup.segments,?_,?_,?_,?_,callee.heapOrder,callee.oldHeap⟩
  · exact callee.direction.trans (congrArg (fun flags => flags.direction) setup.flags)
  · exact callee.interrupt.trans (congrArg (fun flags => flags.interrupt) setup.flags)
  · exact callee.trap.trans (congrArg (fun flags => flags.trap) setup.flags)
  · intro offset above bounded
    have calledAbove : ((evalApplicationPrep4 before).regs .sp).toNat ≤ offset.toNat := by rw [calledNat]; omega
    exact (callee.callerWords offset calledAbove bounded).trans
      (eval_application_prep_caller_word entry ss lower upper above bounded)

/-- A derived Evlis return supplies the complete three-step actual Apply input.
Current output atomic bounds remain explicit resource obligations. -/
theorem eval_application_evlis_to_apply {input output : AssemblyLisp.EvalState} {before returned : State}
    {function arguments values environment : Ptr}
    (setup : EvalApplicationEvlisPre input before (evalApplicationPrep4 before) function arguments environment)
    (callee : EvlisProcedurePost input output (evalApplicationPrep4 before) returned values)
    (environmentWord : before.regs .dx = encodePtr environment)
    (entry : before.ip = 429) (cs : before.segments .cs = 0x7c0) (ss : before.segments .ss = 0x7c0)
    (lower : 520 ≤ (before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1 < 32768)
    (outputAtomicBelow : ∀ symbol car cdr, output.atomicFields symbol = some (car,cdr) →
      symbol+3 < (before.regs .sp).toNat-6) :
    ArchitectureCore.Steps 3 returned (evalApplyPrep3 returned) ∧
      EvalApplyPre output returned (evalApplyPrep3 returned) function values environment input.data.next ∧
      (∀ actual, ArchitectureCore.Steps 3 returned actual →
        EvalApplyPre output returned actual function values environment input.data.next) := by
  have post := eval_application_evlis_return_bridge setup callee environmentWord entry ss lower upper
  have first := application_bridge_decrement (before.regs .sp) (by omega)
  have second := application_bridge_decrement (before.regs .sp-2) (by rw [first]; omega)
  have third := application_bridge_decrement (before.regs .sp-2-2) (by rw [second,first]; omega)
  have returnedNat : (returned.regs .sp).toNat = (before.regs .sp).toNat-6 := by
    rw [post.stack,third,second,first]
    omega
  have atomic : ∀ symbol car cdr, output.atomicFields symbol = some (car,cdr) →
      symbol+3 < (returned.regs .sp).toNat := by rw [returnedNat]; exact outputAtomicBelow
  exact eval_apply_entry post.representation post.savedFunction post.valuesWord post.environmentWord
    post.functionBound post.valuesBound post.environmentBound post.savedMark post.savedEnvironment post.code post.entry
    ((congrFun post.segments .cs).trans cs) ((congrFun post.segments .ss).trans ss)
    (by rw [returnedNat]; omega) (by rw [returnedNat]; omega) atomic

end SectorLisp.X86

#print axioms SectorLisp.X86.eval_application_prep_caller_word
#print axioms SectorLisp.X86.eval_application_evlis_return_bridge
#print axioms SectorLisp.X86.eval_application_evlis_to_apply
