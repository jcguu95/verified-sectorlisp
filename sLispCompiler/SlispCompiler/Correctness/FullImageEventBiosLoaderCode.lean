import SlispCompiler.Correctness.FullImageEventBiosLoader
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
/- Every handler byte and actual initial cursor are loader conclusions.
   Aided by Muse Spark and Codex. -/
theorem loadEventBiosImage_keyboard_code (image : Image) (world : BiosWorld) :
    FullImageKeyboardQueueCodeLoaded (loadEventBiosImage image world) := by
  intro index bound
  have casesIndex : index=0 ∨ index=1 ∨ index=2 ∨ index=3 ∨ index=4 ∨ index=5 ∨ index=6 ∨ index=7 ∨ index=8 ∨ index=9 ∨ index=10 ∨ index=11 ∨ index=12 ∨ index=13 ∨ index=14 ∨ index=15 ∨ index=16 ∨ index=17 ∨ index=18 := by
    change index<19 at bound
    omega
  rcases casesIndex with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals subst index
  all_goals simp [loadEventBiosImage,setMemory,fullImageEventBiosMemory,
    physical,fullImageKeyboardQueueSegment,fullImageKeyboardQueueBytes]

theorem loadEventBiosImage_keyboard_cursor (image : Image) (world : BiosWorld) :
    read16 (loadEventBiosImage image world).memory (physical fullImageKeyboardQueueSegment 256)=512 := by
  simp [loadEventBiosImage,setMemory,fullImageEventBiosMemory,read16,physical,fullImageKeyboardQueueSegment]
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.loadEventBiosImage_keyboard_code
#print axioms SlispCompiler.Correctness.loadEventBiosImage_keyboard_cursor
