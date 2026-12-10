import SectorLisp.RecursiveGC

namespace SectorLisp.C

/-- Physical encoding of the original shared DAG, before any scratch writes. -/
def sharedSourceMemory : Memory := fun x =>
  if x = -2 then 1 else
  if x = -4 then -2 else
  if x = -6 then -2 else
  if x = -5 then -4 else 0

theorem shared_source_layout : SourceLayout sharedSourceMemory sharedHeap := by
  intro a p q hc
  by_cases h0 : a = 0
  · subst a
    simp [sharedHeap] at hc
    rcases hc with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  · by_cases h1 : a = 1
    · subst a
      simp [sharedHeap] at hc
      rcases hc with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
    · by_cases h2 : a = 2
      · subst a
        simp [sharedHeap] at hc
        rcases hc with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl⟩
      · simp [sharedHeap, h0, h1, h2] at hc

def sharedCollectedMemory : Memory :=
  consWords (consWords (consWords (consWords sharedSourceMemory 3 1 0)
    4 1 0) 5 (-4) 0) 6 (-2) (-6)

/-- Actual live-word recursion produces four copied cons cells and returns
the adjusted final root. Source reads and scratch writes both occur in this run. -/
theorem shared_wordGc_runs : wordGc 0 6 4 sharedSourceMemory (-6) (-6) =
    some ⟨sharedCollectedMemory, -14, -8⟩ := by rfl

theorem shared_source_bound : SourceBound sharedHeap 3 := by
  intro a p q hc
  by_cases ha : a < 3
  · exact ha
  · have h0 : a ≠ 0 := by omega
    have h1 : a ≠ 1 := by omega
    have h2 : a ≠ 2 := by omega
    simp [sharedHeap, h0, h1, h2] at hc

/-- End-to-end witness from the original physical source, through recursive
Gc and overlapping compaction, to a C-readable tree at the returned root. -/
theorem shared_recursive_then_move :
    CRepresents (move 8 sharedCollectedMemory 0 (-6)).memory (-8) sharedValue := by
  have closed : OldClosed sharedHeap 0 := by intro a p q ha; omega
  obtain ⟨out, execution, result⟩ := collector_then_move shared_source_layout
    shared_source_bound closed (by decide) shared_represents copy_shared_runs
  have eq : physicalResult 0 3 out copiedShared =
      (⟨sharedCollectedMemory, -14, -8⟩ : GcResult) :=
    Option.some.inj (execution.symm.trans shared_wordGc_runs)
  have memory := congrArg GcResult.memory eq
  change out = sharedCollectedMemory at memory
  change CRepresents (move 8 out 0 (-6)).memory (-8) sharedValue at result
  rw [memory] at result
  exact result

end SectorLisp.C

#print axioms SectorLisp.C.shared_wordGc_runs
#print axioms SectorLisp.C.shared_recursive_then_move
