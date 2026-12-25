import SlispCompiler.Correctness.FullImageEventBiosKeyboardEnvironment
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
/- Event BIOS initialization preserves every boot-data and native-code byte.
   Aided by Muse Spark and Codex. -/
theorem fullImageEventBiosMemory_boot_byte (base : Memory) (world : BiosWorld) (offset : Word) :
    fullImageEventBiosMemory base world (physical 0x7c0 offset)=base (physical 0x7c0 offset) := by
  have address := physical_boot_toNat offset
  have upper := offset.isLt
  exact fullImageEventBiosMemory_outside base world _ (Or.inr (by omega)) (Or.inl (by omega))

theorem fullImageEventBiosMemory_boot_word (base : Memory) (world : BiosWorld) (offset : Word) :
    read16 (fullImageEventBiosMemory base world) (physical 0x7c0 offset)=read16 base (physical 0x7c0 offset) := by
  have address := physical_boot_toNat offset
  have upper := offset.isLt
  have next := address_next_toNat (show (physical 0x7c0 offset).toNat+1<1048576 by omega)
  unfold read16
  rw [fullImageEventBiosMemory_boot_byte]
  rw [fullImageEventBiosMemory_outside base world _ (Or.inr (by omega)) (Or.inl (by omega))]

theorem fullImageEventBiosMemory_native_byte (base : Memory) (world : BiosWorld) (offset : Word) :
    fullImageEventBiosMemory base world (physical 0x2000 offset)=base (physical 0x2000 offset) := by
  have upper := offset.isLt
  have address : (physical 0x2000 offset).toNat=131072+offset.toNat := by
    change (131072+offset.toNat)%1048576=131072+offset.toNat
    exact Nat.mod_eq_of_lt (by omega)
  exact fullImageEventBiosMemory_outside base world _ (Or.inr (by omega)) (Or.inl (by omega))

theorem loadEventBiosImage_code {image : Image} (world : BiosWorld)
    (segment : image.executionSegment=0x2000) (loaded : CodeBytesLoaded image (loadBiosImage image)) :
    CodeBytesLoaded image (loadEventBiosImage image world) := by
  intro index byte found
  change fullImageEventBiosMemory (loadBiosImage image).memory world _=byte
  rw [segment,show BitVec.ofNat 16 0x2000=(0x2000 : Word) by rfl,fullImageEventBiosMemory_native_byte]
  have original := loaded index byte found
  rw [segment,show BitVec.ofNat 16 0x2000=(0x2000 : Word) by rfl] at original
  exact original

theorem loadEventBiosImage_runtime {image : Image} (world : BiosWorld)
    (segment : image.executionSegment=0x2000) (loaded : RuntimePatchesLoaded image (loadBiosImage image)) :
    RuntimePatchesLoaded image (loadEventBiosImage image world) := by
  intro offset byte found
  change fullImageEventBiosMemory (loadBiosImage image).memory world _=byte
  rw [segment,show BitVec.ofNat 16 0x2000=(0x2000 : Word) by rfl,fullImageEventBiosMemory_native_byte]
  have original := loaded offset byte found
  rw [segment,show BitVec.ofNat 16 0x2000=(0x2000 : Word) by rfl] at original
  exact original

theorem loadEventBiosImage_native_entry {image : Image} (world : BiosWorld)
    (segment : image.executionSegment=0x2000) (loaded : NativeEntryBytesLoaded image (loadBiosImage image)) :
    NativeEntryBytesLoaded image (loadEventBiosImage image world) := by
  intro index byte found
  change fullImageEventBiosMemory (loadBiosImage image).memory world _=byte
  rw [segment,show BitVec.ofNat 16 0x2000=(0x2000 : Word) by rfl,fullImageEventBiosMemory_native_byte]
  have original := loaded index byte found
  rw [segment,show BitVec.ofNat 16 0x2000=(0x2000 : Word) by rfl] at original
  exact original

theorem loadEventBiosImage_data {image : Image} (world : BiosWorld)
    (segment : image.layout.segment=0x7c0) (loaded : DataBytesLoaded image (loadBiosImage image)) :
    DataBytesLoaded image (loadEventBiosImage image world) := by
  intro offset byte found
  change fullImageEventBiosMemory (loadBiosImage image).memory world _=byte
  rw [segment,show BitVec.ofNat 16 0x7c0=(0x7c0 : Word) by rfl,fullImageEventBiosMemory_boot_byte]
  have original := loaded offset byte found
  rw [segment,show BitVec.ofNat 16 0x7c0=(0x7c0 : Word) by rfl] at original
  exact original
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImageEventBiosMemory_boot_byte
#print axioms SlispCompiler.Correctness.fullImageEventBiosMemory_boot_word
#print axioms SlispCompiler.Correctness.fullImageEventBiosMemory_native_byte
#print axioms SlispCompiler.Correctness.loadEventBiosImage_code
#print axioms SlispCompiler.Correctness.loadEventBiosImage_runtime
#print axioms SlispCompiler.Correctness.loadEventBiosImage_native_entry
#print axioms SlispCompiler.Correctness.loadEventBiosImage_data
