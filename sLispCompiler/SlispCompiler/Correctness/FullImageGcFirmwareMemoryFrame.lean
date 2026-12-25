import SlispCompiler.Correctness.FullImageFirmwareMemoryFrame
import SectorLisp.X86.GcCollection

/- Convert the actual bounded collection footprint into a composable external
memory frame. Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86

theorem fullImage_gc_firmware_memory_frame {before out : State} {mark next depth : Nat}
    (capacity : next≤8192)
    (frame : ∀ point : Address, CollectionOutside before mark next depth point →
      out.memory point=before.memory point) : FullImageFirmwareMemoryFrame before out := by
  intro point outside
  apply frame
  unfold CollectionOutside
  rcases outside with low | high
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inr (by omega))

end SlispCompiler.Correctness
