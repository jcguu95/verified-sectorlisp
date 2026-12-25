import SlispCompiler.Correctness.FullImagePairlisDataFrame
import SlispCompiler.Correctness.FullImagePrintBootWordKeyboardFrame
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
/- Actual anonymous lambda and Pairlis preparation stores preserve firmware.
Aided by Muse Spark and Codex. -/
theorem FullImageKeyboardEnvironment.fullImage_lambda {text : String} {image : Image} {st : State}
    (_compiled : Full.compile text = .ok image)
    {world : BiosWorld} {cursor : Word}
    (data : FullImageKeyboardEnvironment st world cursor)
    (_ds : st.segments .ds = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (floor : 4098 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768) :
    FullImageKeyboardEnvironment (applyLambda4 st) world cursor := by
  have decrement := word_decrement_toNat (st.regs .sp) 2 (by omega)
  have stored := data.boot_word (value:=loadWord st .ds (st.regs .bx+st.regs .ax)) ss (by rw [decrement];omega)
  apply stored.memory_frame
  exact (apply_lambda_frame st).2.2.2.2.2.2.2.2.1

theorem FullImageKeyboardEnvironment.fullImage_pairlis_prep4 {text : String} {image : Image} {st : State}
    (_compiled : Full.compile text = .ok image)
    {world : BiosWorld} {cursor : Word}
    (data : FullImageKeyboardEnvironment st world cursor)
    (_ds : st.segments .ds = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (floor : 4100 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768) :
    FullImageKeyboardEnvironment (fullImagePairlisPrep4Arch st) world cursor := by
  let first := gcFresh308After st
  let second := fullImagePairlisMovArch false first
  let third := fullImagePairlisMovArch true second
  have decrement := word_decrement_toNat (st.regs .sp) 2 (by omega)
  have firstStore := data.boot_word (value:=fullImageGcFreshPushValue st) ss (by rw [decrement];omega)
  have data1 : FullImageKeyboardEnvironment first world cursor := firstStore.memory_frame rfl
  have data3 : FullImageKeyboardEnvironment third world cursor := data1.memory_frame rfl
  have nat3 : (third.regs .sp).toNat = (st.regs .sp).toNat-2 := by
    change (st.regs .sp-(2 : Word)).toNat = _
    exact decrement
  have decrement3 := word_decrement_toNat (third.regs .sp) 2 (by rw [nat3];omega)
  have finalStore := data3.boot_word (value:=third.ip+3) (show third.segments .ss = 0x7c0 from ss)
    (by rw [decrement3,nat3];omega)
  exact finalStore.memory_frame rfl

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.FullImageKeyboardEnvironment.fullImage_lambda
#print axioms SlispCompiler.Correctness.FullImageKeyboardEnvironment.fullImage_pairlis_prep4
