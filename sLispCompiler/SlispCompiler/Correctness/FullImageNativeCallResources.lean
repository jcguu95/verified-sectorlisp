import SlispCompiler.Correctness.FullImageNativeCallContinuation
import SlispCompiler.Correctness.FullImagePairlisFirstConsCallResources
import SlispCompiler.Correctness.FullImageConsReadResources
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
/- Native CALL's actual two-byte store preserves the source-local common ABI.
Aided by Muse Spark and Codex. -/
theorem fullImage_native_call_common (displacement : SectorLisp.X86.Word) {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {st : SectorLisp.X86.State} {limit reserve childReserve : Nat} {localEnvironment : Ptr}
    (compiled : Full.compile text=.ok image) (pre : FullImageCallPre image semantic st limit reserve localEnvironment)
    (covered : 2+childReserve≤reserve) :
    FullImageCallPre image semantic (fullImageRamNearCallArch displacement st) limit childReserve localEnvironment := by
  have first := fullImage_pairlis_first_cons_call_resources compiled pre covered
  have memory : (fullImageRamNearCallArch displacement st).memory=(fullImagePairlisFirstConsCallArch st).memory := rfl
  have segments : (fullImageRamNearCallArch displacement st).segments=(fullImagePairlisFirstConsCallArch st).segments := by funext segment;cases segment <;> rfl
  have regs : (fullImageRamNearCallArch displacement st).regs=(fullImagePairlisFirstConsCallArch st).regs := by funext register;cases register <;> rfl
  exact first.readonly_control memory segments regs rfl

theorem fullImage_native_call_caller_word (displacement : SectorLisp.X86.Word) {st : SectorLisp.X86.State}
    (ss : st.segments .ss=0x7c0) (lower : 2≤(st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1<32768)
    {offset : SectorLisp.X86.Word} (above : (st.regs .sp).toNat≤offset.toNat) (bounded : offset.toNat+1<32768) :
    SectorLisp.X86.loadWord (fullImageRamNearCallArch displacement st) .ss offset=SectorLisp.X86.loadWord st .ss offset := by
  have memory : (fullImageRamNearCallArch displacement st).memory=(fullImagePairlisFirstConsCallArch st).memory := rfl
  have segment : (fullImageRamNearCallArch displacement st).segments .ss=(fullImagePairlisFirstConsCallArch st).segments .ss := rfl
  unfold SectorLisp.X86.loadWord
  rw [memory,segment]
  exact fullImage_pairlis_first_cons_call_caller_word ss lower upper above bounded

/-- The original source-local callee floor derives the stack layout; no
additional guessed write interval or stronger semantic capacity is required. -/
theorem fullImage_native_call_data (displacement : SectorLisp.X86.Word) {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {st : SectorLisp.X86.State} {limit reserve childReserve : Nat} {localEnvironment : Ptr}
    (compiled : Full.compile text=.ok image) (pre : FullImageCallPre image semantic st limit reserve localEnvironment)
    (covered : 2+childReserve≤reserve) (calleeFloor : 15904≤childReserve)
    (data : DataBytesLoaded image st) : DataBytesLoaded image (fullImageRamNearCallArch displacement st) := by
  have ss : st.segments .ss=0x7c0 := by rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have offset : (st.regs .sp-2).toNat=(st.regs .sp).toNat-2 := word_decrement_toNat _ 2 (by have := pre.room.lower;omega)
  have layout : FullImageDataStackWordLayout st (st.regs .sp-2) :=
    ⟨pre.representation.runtime.evaluation.heap.ds,ss,by rw [offset];have := pre.room.lower;omega,
      by rw [offset];have := pre.room.upper;omega⟩
  have floor : 4096≤(st.regs .sp-2).toNat := by rw [offset];have := pre.room.lower;omega
  have stored := data.fullImage_stack_store compiled layout floor (value:=st.ip+3)
  intro i byte member
  have memory : (fullImageRamNearCallArch displacement st).memory=(storeWord st .ss (st.regs .sp-2) (st.ip+3)).memory := rfl
  rw [memory]
  exact stored i byte member

end SlispCompiler.Correctness
