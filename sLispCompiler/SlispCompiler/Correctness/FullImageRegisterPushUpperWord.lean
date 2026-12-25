import SlispCompiler.Correctness.FullImageRegisterPushResources
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Preserve actual upper boot data words through a real register PUSH.
   Aided by Muse Spark and Codex. -/
theorem fullImage_register_push_upper_word (register : Reg) (distinct : register≠.sp)
    {before : State} {offset : Word}
    (ss : before.segments .ss=0x7c0) (ds : before.segments .ds=0x7c0)
    (lower : 2≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (high : 32768≤offset.toNat) (bounded : offset.toNat+1<65536) :
    loadWord (execute (.push (.reg register)) 1 before) .ds offset=loadWord before .ds offset := by
  have point : (physical (before.segments .ds) offset).toNat=31744+offset.toNat := by rw [ds,physical_boot_toNat]
  have next : (physical (before.segments .ds) offset+1).toNat=31744+offset.toNat+1 := by
    rw [address_next_toNat (by rw [point];omega),point]
  have first := fullImage_register_push_byte_frame register distinct ss lower upper
    (address:=physical (before.segments .ds) offset) (Or.inr (by rw [point];omega))
  have second := fullImage_register_push_byte_frame register distinct ss lower upper
    (address:=physical (before.segments .ds) offset+1) (Or.inr (by rw [next];omega))
  have segments : (execute (.push (.reg register)) 1 before).segments=before.segments :=
    (fullImage_register_push_resources_frame register distinct before).2.2.2.2.2.2.1
  unfold loadWord;rw [segments];unfold read16;rw [first,second]
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_register_push_upper_word
