/- Live high DS boundary words survive actual low namespace MOVSB.
   Aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageInternMovsbSourceEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 262144
theorem fullImage_intern_copy_high_live_word {image : Image} {semantic : RuntimeEvalState}
    {before : State} {frontier : Word} {limit reserve scratch : Nat} {token : List Byte}
    (pre : FullImageInternSearchResources image semantic before frontier limit reserve)
    (source : before.regs .si=BitVec.ofNat 16 scratch)
    (destination : before.regs .di=BitVec.ofNat 16 semantic.finish)
    (count : before.regs .cx=BitVec.ofNat 16 (token.length+1))
    (sourceEnd : scratch+token.length+1<65536) (within : semantic.finish+token.length+1≤limit)
    {offset : Word} (high : 65532≤offset.toNat) (upper : offset.toNat+1<65536) :
    loadWord (internCopy before) .ds offset=loadWord before .ds offset := by
  have ds : before.segments .ds=0x7c0 := pre.projection.representation.runtime.evaluation.heap.ds
  have es : before.segments .es=0x7c0 :=
    (pre.projection.extraSegment.trans pre.projection.dataSegment.symm).trans ds
  have forward : before.flags.direction=false := pre.projection.direction
  have destinationEnd : semantic.finish+token.length+1<32768 := by
    have bound := pre.projection.representation.spare.bounded;omega
  have bytes (point : Address) (bound : 97276≤point.toNat) : (internCopy before).memory point=before.memory point :=
    intern_copy_byte_frame source destination count forward ds es sourceEnd destinationEnd
      (Or.inr (by omega))
  have point : (physical (before.segments .ds) offset).toNat=31744+offset.toNat := by rw [ds,physical_boot_toNat]
  have next : (physical (before.segments .ds) offset+1).toNat=31744+offset.toNat+1 := by
    rw [address_next_toNat (by rw [point];omega),point]
  unfold loadWord read16
  rw [(intern_copy_data_frame before).2.1,bytes _ (by rw [point];omega),bytes _ (by rw [next];omega)]
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_intern_copy_high_live_word
