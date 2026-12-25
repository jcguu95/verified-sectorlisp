import SlispCompiler.Correctness.FullImageEvalApplyAnonymous17Events

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- Compiler data occupies the symbol prefix or upper heap/boundary half.
The actual lower stack writes preserve its loader-provided view. -/
theorem DataBytesLoaded.fullImage_lower_stack {text : String} {image : Image} {st : State} {offset value : Word}
    (compiled : Full.compile text = .ok image) (data : DataBytesLoaded image st)
    (ds : st.segments .ds = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (floor : 4096 ≤ offset.toNat) (upper : offset.toNat+1 < 32768) :
    DataBytesLoaded image (storeWord st .ss offset value) :=
  data.fullImage_stack_store compiled ⟨ds,ss,by omega,upper⟩ floor

theorem DataBytesLoaded.fullImage_lambda {text : String} {image : Image} {st : State}
    (compiled : Full.compile text = .ok image) (data : DataBytesLoaded image st)
    (ds : st.segments .ds = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (floor : 4098 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768) :
    DataBytesLoaded image (applyLambda4 st) := by
  have decrement := word_decrement_toNat (st.regs .sp) 2 (by omega)
  have stored := data.fullImage_lower_stack (value := loadWord st .ds (st.regs .bx+st.regs .ax)) compiled ds ss
    (by rw [decrement];omega) (by rw [decrement];omega)
  intro i byte member
  rw [(apply_lambda_frame st).2.2.2.2.2.2.2.2.1]
  exact stored i byte member

theorem DataBytesLoaded.fullImage_pairlis_prep4 {text : String} {image : Image} {st : State}
    (compiled : Full.compile text = .ok image) (data : DataBytesLoaded image st)
    (ds : st.segments .ds = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (floor : 4100 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768) :
    DataBytesLoaded image (fullImagePairlisPrep4Arch st) := by
  let first := gcFresh308After st
  let second := fullImagePairlisMovArch false first
  let third := fullImagePairlisMovArch true second
  have decrement := word_decrement_toNat (st.regs .sp) 2 (by omega)
  have firstStore := data.fullImage_lower_stack (value := fullImageGcFreshPushValue st) compiled ds ss
    (by rw [decrement];omega) (by rw [decrement];omega)
  have data1 : DataBytesLoaded image first := by intro i byte member;exact firstStore i byte member
  have data3 : DataBytesLoaded image third := by intro i byte member;exact data1 i byte member
  have nat3 : (third.regs .sp).toNat = (st.regs .sp).toNat-2 := by
    change (st.regs .sp-(2 : Word)).toNat = _
    exact decrement
  have decrement3 := word_decrement_toNat (third.regs .sp) 2 (by rw [nat3];omega)
  have finalStore := data3.fullImage_lower_stack (value := third.ip+3) compiled (show third.segments .ds = 0x7c0 from ds)
    (show third.segments .ss = 0x7c0 from ss) (by rw [decrement3,nat3];omega) (by rw [decrement3,nat3];omega)
  intro i byte member
  exact finalStore i byte member

/-- Canonical architecture of the actual sixteen-step anonymous prefix. -/
def fullImageAnonymous16Arch (auxiliary parameterAuxiliary : Bool) (st : State) : State :=
  fullImagePairlisPrep4Arch (pairlisArgument (pairlisDispatch parameterAuxiliary
    (applyLambda4 (applyDispatch auxiliary (evalApplyPrep3 st)))))

theorem DataBytesLoaded.fullImage_anonymous16 {text : String} {image : Image} {st : State}
    (auxiliary parameterAuxiliary : Bool) (compiled : Full.compile text = .ok image) (data : DataBytesLoaded image st)
    (entry : st.ip = 435) (ds : st.segments .ds = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (floor : 4102 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768) :
    DataBytesLoaded image (fullImageAnonymous16Arch auxiliary parameterAuxiliary st) := by
  let prepared := evalApplyPrep3 st
  let dispatched := applyDispatch auxiliary prepared
  let lambda := applyLambda4 dispatched
  let pairlis := pairlisDispatch parameterAuxiliary lambda
  let lods := pairlisArgument pairlis
  have prefixStore := data.fullImage_lower_stack (offset := st.regs .sp) (value := 440) compiled ds ss (by omega) upper
  have dataPrefix : DataBytesLoaded image prepared := by
    intro i byte member;rw [eval_apply_prep_memory entry];exact prefixStore i byte member
  have dispatchFrame := apply_dispatch_frame auxiliary prepared
  have dataDispatch : DataBytesLoaded image dispatched := by
    intro i byte member;rw [dispatchFrame.memory];exact dataPrefix i byte member
  have dsDispatch : dispatched.segments .ds = 0x7c0 := (congrFun dispatchFrame.segments .ds).trans ds
  have ssDispatch : dispatched.segments .ss = 0x7c0 := (congrFun dispatchFrame.segments .ss).trans ss
  have spDispatch : dispatched.regs .sp = st.regs .sp := (congrFun dispatchFrame.registers .sp).trans (eval_apply_prep_frame st).2.2.1
  have dataLambda := dataDispatch.fullImage_lambda compiled dsDispatch ssDispatch
    (by rw [spDispatch];omega) (by rw [spDispatch];exact upper)
  have pairlisFrame := pairlis_dispatch_frame parameterAuxiliary lambda
  have dataLods : DataBytesLoaded image lods := by
    intro i byte member
    change pairlis.memory _ = _
    rw [pairlisFrame.memory];exact dataLambda i byte member
  have dsLods : lods.segments .ds = 0x7c0 :=
    (congrFun pairlisFrame.segments .ds).trans (congrFun (apply_lambda_frame dispatched).2.2.2.2.2.2.1 .ds |>.trans dsDispatch)
  have ssLods : lods.segments .ss = 0x7c0 :=
    (congrFun pairlisFrame.segments .ss).trans (congrFun (apply_lambda_frame dispatched).2.2.2.2.2.2.1 .ss |>.trans ssDispatch)
  have spLods : lods.regs .sp = st.regs .sp-(2 : Word) :=
    (congrFun pairlisFrame.registers .sp).trans ((apply_lambda_frame dispatched).1.trans (congrArg (fun w : Word => w-2) spDispatch))
  have decrement := word_decrement_toNat (st.regs .sp) 2 (by omega)
  have lodsNat : (lods.regs .sp).toNat = (st.regs .sp).toNat-2 := (congrArg BitVec.toNat spLods).trans decrement
  exact dataLods.fullImage_pairlis_prep4 compiled dsLods ssLods (by rw [lodsNat];omega) (by rw [lodsNat];omega)

end SlispCompiler.Correctness
