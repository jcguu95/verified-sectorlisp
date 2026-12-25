/- Actual append PUSH AX preserves the live high data boundary words.
   Aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageInternSearchResources
import SlispCompiler.Correctness.FullImageRegisterPushResources
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 2000000
set_option maxRecDepth 262144

theorem fullImage_intern_append_push_high_live_word
    {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState} {before : State}
    {frontier : Word} {limit reserve : Nat}
    (pre : FullImageInternSearchResources image semantic before frontier limit reserve)
    {offset : Word} (high : 65532≤offset.toNat) (upper : offset.toNat+1<65536) :
    loadWord (execute (.push (.reg .ax)) 1 before) .ds offset=loadWord before .ds offset := by
  have ds : before.segments .ds=0x7c0 := pre.projection.representation.runtime.evaluation.heap.ds
  have ss : before.segments .ss=0x7c0 := (pre.projection.stackSegment.trans pre.projection.dataSegment.symm).trans ds
  have lower : 2≤(before.regs .sp).toNat := by have h:=pre.projection.room.lower;change 512+reserve≤(before.regs .sp).toNat at h;omega
  have stackUpper : (before.regs .sp).toNat+1<32768 := pre.projection.room.upper
  have bytes (point : Address) (bound : 97276≤point.toNat) :
      (execute (.push (.reg .ax)) 1 before).memory point=before.memory point :=
    fullImage_register_push_byte_frame .ax (by decide) ss lower stackUpper (Or.inr (by omega))
  have point : (physical (before.segments .ds) offset).toNat=31744+offset.toNat := by rw [ds,physical_boot_toNat]
  have next : (physical (before.segments .ds) offset+1).toNat=31744+offset.toNat+1 := by
    rw [address_next_toNat (by rw [point];omega),point]
  change read16 (execute (.push (.reg .ax)) 1 before).memory (physical (before.segments .ds) offset)=_
  unfold loadWord read16
  rw [bytes _ (by rw [point];omega),bytes _ (by rw [next];omega)]
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_intern_append_push_high_live_word
