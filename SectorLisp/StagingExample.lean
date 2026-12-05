import SectorLisp.Staging
import SectorLisp.Copy

namespace SectorLisp.C

/-- The copied shared-DAG example uses scratch cells 3,4,5,6. -/
theorem shared_region : RegionRep copiedShared.heap 0 3 4 (.cell 6) sharedValue := by
  apply RegionRep.scratch (i := 3) (p := .cell 3) (q := .cell 5) (by decide) (by rfl)
  · exact .scratch (i := 0) (by decide) rfl (.atom 1) (.atom 0)
  · apply RegionRep.scratch (i := 2) (p := .cell 4) (q := .atom 0) (by decide) (by rfl)
    · exact .scratch (i := 1) (by decide) rfl (.atom 1) (.atom 0)
    · exact .atom 0

/-- Scratch words contain already-adjusted pointers, as returned by C Gc.
Unspecified cells are zero; this is sufficient for the live scratch fragment. -/
def sharedScratchMemory : Memory := fun x =>
  if x = -8 then 1 else
  if x = -10 then 1 else
  if x = -12 then -4 else
  if x = -14 then -2 else
  if x = -13 then -6 else 0

theorem shared_staged_layout : StagedLayout sharedScratchMemory copiedShared.heap 0 3 4 := by
  constructor
  · intro a p q ha
    omega
  · intro i p q hi hc
    have casesI : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases casesI with rfl | rfl | rfl | rfl
    all_goals
      simp [copiedShared, write, sharedHeap] at hc
      rcases hc with ⟨rfl, rfl⟩
      constructor <;> rfl

/-- Nonvacuity of the physical bridge: the modeled predecrement move creates
an encoded C-readable result at -8 with the expected Lisp tree contents.
Source [-14,-6) and destination [-8,0) overlap in this example. -/
theorem shared_after_physical_move :
    CRepresents (move 8 sharedScratchMemory 0 (-6)).memory (-8) sharedValue := by
  simpa [frontier, encodePtr, mapPtr, renumber, cellAddress] using
    staging_preserves sharedScratchMemory copiedShared.heap 0 3 4 (by decide)
      shared_staged_layout shared_region

end SectorLisp.C

#print axioms SectorLisp.C.shared_after_physical_move
