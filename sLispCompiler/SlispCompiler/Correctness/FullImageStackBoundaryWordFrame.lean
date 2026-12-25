import SlispCompiler.Correctness.FullImageStackBoundaryLive

/- A local boundary frame follows from actual preserved SS words.
Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86

theorem FullImageStackBoundary.ss_words {before out : State}
    (boundary : FullImageStackBoundary before)
    (beforeSegments : before.segments .ds = before.segments .ss)
    (afterSegments : out.segments .ds = out.segments .ss)
    (words : ∀ offset : Word, loadWord out .ss offset = loadWord before .ss offset) :
    FullImageStackBoundary out := by
  have beforeWord (offset : Word) : loadWord before .ds offset = loadWord before .ss offset := by
    unfold loadWord
    rw [beforeSegments]
  have afterWord (offset : Word) : loadWord out .ds offset = loadWord out .ss offset := by
    unfold loadWord
    rw [afterSegments]
  unfold FullImageStackBoundary at *
  rw [afterWord, words, ← beforeWord]
  exact boundary

end SlispCompiler.Correctness
