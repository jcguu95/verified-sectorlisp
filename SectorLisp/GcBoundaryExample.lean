import SectorLisp.GcBoundary

namespace SectorLisp.C

theorem encodePtr_injective : Function.Injective encodePtr := by
  intro p q eq
  cases p with
  | atom s =>
    cases q with
    | atom t =>
      change (s : Int) = (t : Int) at eq
      have same : s = t := by omega
      subst t
      rfl
    | cell b =>
      change (s : Int) = cellAddress b at eq
      have := cellAddress_negative b
      omega
  | cell a =>
    cases q with
    | atom t =>
      change cellAddress a = (t : Int) at eq
      have := cellAddress_negative a
      omega
    | cell b =>
      change cellAddress a = cellAddress b at eq
      unfold cellAddress at eq
      have same : a = b := by omega
      subst b
      rfl

theorem shared_heapInvariant : HeapInvariant sharedHeap 3 := by
  refine ⟨?_, ?_, shared_source_fresh⟩
  · intro a p q hc
    by_cases h0 : a = 0
    · subst a
      simp [sharedHeap] at hc
      rcases hc with ⟨rfl, rfl⟩
      exact ⟨trivial, trivial⟩
    · by_cases h1 : a = 1
      · subst a
        simp [sharedHeap] at hc
        rcases hc with ⟨rfl, rfl⟩
        exact ⟨by simp [OldPtr], trivial⟩
      · by_cases h2 : a = 2
        · subst a
          simp [sharedHeap] at hc
          rcases hc with ⟨rfl, rfl⟩
          exact ⟨by simp [OldPtr], by simp [OldPtr]⟩
        · simp [sharedHeap, h0, h1, h2] at hc
  · intro a ha
    have possibilities : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases possibilities with rfl | rfl | rfl
    · exact ⟨.atom 1, .atom 0, rfl⟩
    · exact ⟨.cell 0, .atom 0, rfl⟩
    · exact ⟨.cell 0, .cell 1, rfl⟩

/-- The exact mixed trace yields a complete valid heap, with the formerly
shared leaf represented by two distinct cons addresses. -/
theorem shared_boundary_state :
    ∃ h, HeapInvariant h 4 ∧ SourceLayout (move 8 sharedCollectedMemory 0 (-6)).memory h ∧
      Represents h (.cell 3) sharedValue ∧
      h 3 = some (.cell 0, .cell 2) ∧ h 2 = some (.cell 1, .atom 0) := by
  obtain ⟨h, next, root, count, scratch, final, pointer, layout, valid, live, tree,
    agree, roots, size⟩ := gc_boundary_invariant shared_heapInvariant shared_source_layout
      (by decide) shared_represents mixed_shared_run
  have countEq : count = 4 := by
    change -14 = frontier (3 + count) at scratch
    unfold frontier at scratch
    omega
  subst count
  have nextEq : next = 4 := by simpa using final
  subst next
  have rootEq : root = .cell 3 := encodePtr_injective pointer.symm
  subst root
  obtain ⟨u, v, hc⟩ := valid.filled 3 (by decide)
  have words := layout 3 u v hc
  have hu : u = .cell 0 := encodePtr_injective words.1.symm
  have hv : v = .cell 2 := encodePtr_injective words.2.symm
  subst u
  subst v
  obtain ⟨p, q, hd⟩ := valid.filled 2 (by decide)
  have tail := layout 2 p q hd
  have hp : p = .cell 1 := encodePtr_injective tail.1.symm
  have hq : q = .atom 0 := encodePtr_injective tail.2.symm
  subst p
  subst q
  exact ⟨h, valid, layout, tree, hc, hd⟩

/-- Evaluation can allocate from the recovered frontier with its escaped
result as a child, preserving that result's pointer identity. -/
theorem shared_can_allocate_again :
    ∃ h, Represents h (.cell 3) sharedValue ∧
      HeapInvariant (write h 4 (.cell 3, .atom 0)) 5 ∧
      SourceLayout
        (consWords (move 8 sharedCollectedMemory 0 (-6)).memory 4 (-8) 0)
        (write h 4 (.cell 3, .atom 0)) ∧
      OldAgree h (write h 4 (.cell 3, .atom 0)) 4 := by
  obtain ⟨h, valid, layout, tree, root, tail⟩ := shared_boundary_state
  have boundary := evaluator_cons_boundary valid layout
    (p := .cell 3) (q := .atom 0) (by simp [OldPtr]) trivial
  exact ⟨h, tree, boundary.1, boundary.2.1, boundary.2.2.1⟩

end SectorLisp.C

#print axioms SectorLisp.C.encodePtr_injective
#print axioms SectorLisp.C.shared_heapInvariant
#print axioms SectorLisp.C.shared_boundary_state
#print axioms SectorLisp.C.shared_can_allocate_again
