import SlispCompiler.Correctness.FullImageConsReadResources
import SlispCompiler.Correctness.FullImageFreshGcPrefix

/- INT scratch writes preserve the caller reserve after actual IRET restores SP.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_interrupt_scratch_layout {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {st : State} {limit reserve distance : Nat} {localEnvironment : Ptr}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic st limit reserve localEnvironment) (charge : distance≤reserve) :
    FullImageDataStackWordLayout st (st.regs .sp-BitVec.ofNat 16 distance) := by
  have offset := word_decrement_toNat (st.regs .sp) distance (by have := pre.room.lower;omega)
  refine ⟨pre.representation.runtime.evaluation.heap.ds,?_,?_,?_⟩
  · rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  · rw [offset];have := pre.room.lower;omega
  · rw [offset];have := pre.room.upper;omega

theorem FullImageCallPre.interrupt_scratch_store {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {st : State} {limit reserve distance : Nat} {localEnvironment : Ptr}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic st limit reserve localEnvironment)
    (charge : distance≤reserve) (value : Word) :
    FullImageCallPre image semantic (storeWord st .ss (st.regs .sp-BitVec.ofNat 16 distance) value) limit reserve localEnvironment := by
  have ss : st.segments .ss=0x7c0 := by rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have layout := fullImage_interrupt_scratch_layout compiled pre charge
  have offset := word_decrement_toNat (st.regs .sp) distance (by have := pre.room.lower;omega)
  have representation := RuntimeSpareRep.fullImage_stack_store (value:=value) pre.representation layout
    (by rw [offset];have := pre.room.spare;omega)
    (by intro symbol car cdr found;rw [offset];have := pre.room.atomic symbol car cdr found;omega)
  have room : RuntimeStackRoom semantic (storeWord st .ss (st.regs .sp-BitVec.ofNat 16 distance) value) limit reserve :=
    ⟨pre.room.lower,pre.room.upper,pre.room.spare,pre.room.atomic⟩
  have native := pre.nativeCode.fullImage_stack_store compiled ss layout.upper (value:=value)
  have runtime := pre.runtimeWrites.fullImage_stack_store compiled ss layout.upper (value:=value)
  have patched := pre.patchedRuntime.fullImage_stack_store compiled ss layout.upper (value:=value)
  exact fullImageCallPre_control_frame pre representation room native runtime patched rfl rfl rfl rfl

theorem fullImage_interrupt_scratch_data {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {st : State} {limit reserve distance : Nat} {localEnvironment : Ptr}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic st limit reserve localEnvironment)
    (data : DataBytesLoaded image st) (charge : distance≤reserve) (dataFloor : 4096+distance≤512+reserve) (value : Word) :
    DataBytesLoaded image (storeWord st .ss (st.regs .sp-BitVec.ofNat 16 distance) value) := by
  have layout := fullImage_interrupt_scratch_layout compiled pre charge
  have offset := word_decrement_toNat (st.regs .sp) distance (by have := pre.room.lower;omega)
  exact data.fullImage_stack_store compiled layout (by rw [offset];have := pre.room.lower;omega)

end SlispCompiler.Correctness
