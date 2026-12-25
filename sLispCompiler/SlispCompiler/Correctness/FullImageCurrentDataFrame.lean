import SlispCompiler.Correctness.FullImageNativeSourceStackBoundary
import SlispCompiler.Correctness.FullImageFreshGcPrefix
import SlispCompiler.Correctness.FullImageRetFreshEventBridge

/- Immutable compiler data is a transported invariant, not equality of the
current heap to the initial heap. Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 1000000

theorem DataBytesLoaded.readonly {image : Image} {before out : State}
    (data : DataBytesLoaded image before) (memory : out.memory=before.memory) : DataBytesLoaded image out := by
  intro offset byte member
  rw [memory]
  exact data offset byte member

theorem DataBytesLoaded.ss_words {image : Image} {before out : State}
    (data : DataBytesLoaded image before)
    (beforeSegment : before.segments .ss=BitVec.ofNat 16 image.layout.segment)
    (afterSegment : out.segments .ss=BitVec.ofNat 16 image.layout.segment)
    (words : ∀ offset : Word, loadWord out .ss offset=loadWord before .ss offset) : DataBytesLoaded image out := by
  intro offset byte member
  have word := congrArg SectorLisp.Intel8086.BusAccess.lowByte (words (BitVec.ofNat 16 offset))
  unfold loadWord at word
  rw [beforeSegment,afterSegment,fullImageRam_read16_lowByte,fullImageRam_read16_lowByte] at word
  exact word.trans (data offset byte member)

theorem DataBytesLoaded.native_source_header {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {st : State} {limit reserve : Nat} {environment : Ptr}
    (compiled : Full.compile text=.ok image) (pre : FullImageCallPre image semantic st limit reserve environment)
    (data : DataBytesLoaded image st) (floor : 4098≤(st.regs .sp).toNat)
    (head tail : Ptr) (node site reject : Nat) :
    DataBytesLoaded image (nativeSourceHeaderFinal head tail node site reject st) := by
  have decrement : (st.regs .sp-2).toNat=(st.regs .sp).toNat-2 := word_decrement_toNat _ 2 (by omega)
  have ss : st.segments .ss=0x7c0 := by
    rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have layout : FullImageDataStackWordLayout st (st.regs .sp-2) :=
    ⟨pre.representation.runtime.evaluation.heap.ds,ss,by rw [decrement];omega,by rw [decrement];have := pre.room.upper;omega⟩
  have stored := data.fullImage_stack_store compiled layout (value:=st.regs .si) (by rw [decrement];omega)
  have pushed : DataBytesLoaded image (nativeSourceCellAfterPush st) := by
    intro offset byte member
    exact stored offset byte member
  exact pushed.readonly (nativeSourceHeaderFinal_memory_segments head tail node site reject st).1

end SlispCompiler.Correctness
