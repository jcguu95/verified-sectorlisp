import SlispCompiler.Correctness.FullImageCanonicalEventEntry
import SlispCompiler.Correctness.FullImageLoaderUnwrittenMemory
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
/- The actual old loader BIOS and the verified event keyboard handler have
   incompatible INT16 vectors. Aided by Muse Spark and Codex. -/
theorem loadBiosImage_keyboard_vector (image : Image) :
    read16 (loadBiosImage image).memory 88=256 ∧
    read16 (loadBiosImage image).memory 90=0xf000 := by
  constructor <;> simp [loadBiosImage,setMemory,write16,read16,storeByte,physical]

theorem loadBiosImage_not_keyboard_queue_vector (image : Image) :
    ¬ FullImageKeyboardQueueVectorLoaded (loadBiosImage image) := by
  intro vector
  have old := (loadBiosImage_keyboard_vector image).1
  have new := vector.1
  rw [old] at new
  exact (by decide : (256 : Word)≠0) new

theorem loadBiosImage_not_keyboard_environment (image : Image) (world : BiosWorld) (cursor : Word) :
    ¬ FullImageKeyboardEnvironment (loadBiosImage image) world cursor := by
  intro environment
  exact loadBiosImage_not_keyboard_queue_vector image environment.vector
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.loadBiosImage_keyboard_vector
#print axioms SlispCompiler.Correctness.loadBiosImage_not_keyboard_queue_vector
#print axioms SlispCompiler.Correctness.loadBiosImage_not_keyboard_environment
