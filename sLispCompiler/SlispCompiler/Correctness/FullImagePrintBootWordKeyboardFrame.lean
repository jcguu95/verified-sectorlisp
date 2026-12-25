import SlispCompiler.Correctness.FullImageFirmwareKeyboardFrame
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Actual boot-segment word writes preserve both BIOS and private keyboard RAM.
Aided by Muse Spark and Codex. -/
theorem fullImage_firmware_boot_word_frame {before : State} {offset value : Word}
    (ss : before.segments .ss=0x7c0) (upper : offset.toNat+1<65536) :
    FullImageFirmwareMemoryFrame before (storeWord before .ss offset value) := by
  have address : (physical (before.segments .ss) offset).toNat=31744+offset.toNat := by
    rw [ss,physical_boot_toNat]
  intro point outside
  change write16 before.memory (physical (before.segments .ss) offset) value point=before.memory point
  exact write16_interval_frame (lower:=31744) (upper:=97280)
    (by rw [address];omega) (by rw [address];omega) (by rw [address];omega) outside

theorem FullImageKeyboardEnvironment.boot_word {before : State} {world : BiosWorld} {cursor offset value : Word}
    (keyboard : FullImageKeyboardEnvironment before world cursor)
    (ss : before.segments .ss=0x7c0) (upper : offset.toNat+1<65536) :
    FullImageKeyboardEnvironment (storeWord before .ss offset value) world cursor :=
  (fullImage_firmware_boot_word_frame ss upper).keyboard_environment keyboard rfl
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_firmware_boot_word_frame
#print axioms SlispCompiler.Correctness.FullImageKeyboardEnvironment.boot_word
