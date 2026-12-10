import SectorLisp.EvalHeap
import SectorLisp.MixedGC

namespace SectorLisp.C

def mapCell (f : Nat → Nat) (c : Cell) : Cell := (mapPtr f c.1, mapPtr f c.2)

/-- Logical heap after the real epilogue. Old cells retain identity; evaluation
garbage is discarded and the copied suffix is relocated to the saved mark. -/
def compactHeap (h : Heap) (mark base count : Nat) : Heap := fun a =>
  if a < mark then h a else
  if a < mark + count then (h (base + (a - mark))).map (mapCell (renumber mark base)) else none

theorem compactHeap_old (h : Heap) (mark base count a : Nat) (old : a < mark) :
    compactHeap h mark base count a = h a := by simp [compactHeap, old]

theorem compactHeap_scratch (h : Heap) (mark base count i : Nat) (hi : i < count) :
    compactHeap h mark base count (mark + i) =
      (h (base + i)).map (mapCell (renumber mark base)) := by
  have hn : ¬ mark + i < mark := by omega
  have hc : mark + i < mark + count := by omega
  simp [compactHeap, hn, hc]

theorem compactHeap_fresh (h : Heap) (mark base count : Nat) :
    FreshFrom (compactHeap h mark base count) (mark + count) := by
  intro a ha
  have hm : ¬ a < mark := by omega
  have hc : ¬ a < mark + count := by omega
  simp [compactHeap, hm, hc]

theorem compactHeap_prefix {h : Heap} {mark base count : Nat} (order : mark ≤ base)
    (filled : HeapPrefix h (base + count)) :
    HeapPrefix (compactHeap h mark base count) (mark + count) := by
  intro a ha
  by_cases old : a < mark
  · obtain ⟨p, q, hc⟩ := filled a (by omega)
    exact ⟨p, q, by rw [compactHeap_old h mark base count a old]; exact hc⟩
  · have hi : a - mark < count := by omega
    obtain ⟨p, q, hc⟩ := filled (base + (a - mark)) (by omega)
    have idx : a = mark + (a - mark) := by omega
    refine ⟨mapPtr (renumber mark base) p, mapPtr (renumber mark base) q, ?_⟩
    rw [idx, compactHeap_scratch h mark base count (a - mark) hi]
    simp [hc, mapCell]

theorem allowed_oldPtr {mark base next : Nat} (order : mark ≤ base) (hn : base ≤ next)
    {p : Ptr} (allowed : Allowed mark base next p) : OldPtr next p := by
  cases p with
  | atom => trivial
  | cell a => change a < mark ∨ (base ≤ a ∧ a < next) at allowed; change a < next; omega

theorem renumber_order {mark base next a b : Nat} (order : mark ≤ base)
    (ha : Allowed mark base next (.cell a)) (hb : Allowed mark base next (.cell b))
    (earlier : b < a) : renumber mark base b < renumber mark base a := by
  change a < mark ∨ (base ≤ a ∧ a < next) at ha
  change b < mark ∨ (base ≤ b ∧ b < next) at hb
  unfold renumber
  split <;> split <;> omega

theorem mapped_oldPtr {mark base next a : Nat} (order : mark ≤ base)
    (ha : Allowed mark base next (.cell a)) {p : Ptr}
    (allowed : Allowed mark base next p) (earlier : OldPtr a p) :
    OldPtr (renumber mark base a) (mapPtr (renumber mark base) p) := by
  cases p with
  | atom => trivial
  | cell b => exact renumber_order order ha allowed earlier

theorem compactHeap_ordered {h : Heap} {mark base count : Nat} (order : mark ≤ base)
    (ordered : HeapOrdered h) (closed : RegionClosed h mark base (base + count)) :
    HeapOrdered (compactHeap h mark base count) := by
  intro a p q hc
  by_cases old : a < mark
  · rw [compactHeap_old h mark base count a old] at hc
    exact ordered a p q hc
  · by_cases bound : a < mark + count
    · have idx : a = mark + (a - mark) := by omega
      have hi : a - mark < count := by omega
      rw [idx, compactHeap_scratch h mark base count (a - mark) hi] at hc
      cases source : h (base + (a - mark)) with
      | none => simp [source] at hc
      | some cell =>
        rcases cell with ⟨u, v⟩
        have fields : (mapPtr (renumber mark base) u, mapPtr (renumber mark base) v) = (p, q) := by
          simpa [source, mapCell] using hc
        cases fields
        have allowedA : Allowed mark base (base + count) (.cell (base + (a - mark))) :=
          Or.inr ⟨by omega, by omega⟩
        have children := closed _ _ _ allowedA source
        have earlier := ordered _ _ _ source
        have renamed : renumber mark base (base + (a - mark)) = a := by
          rw [renumber_scratch mark base (a - mark) order]
          omega
        rw [← renamed]
        exact ⟨mapped_oldPtr order allowedA children.1 earlier.1,
          mapped_oldPtr order allowedA children.2 earlier.2⟩
    · simp [compactHeap, old, bound] at hc

theorem compactHeap_invariant {h : Heap} {mark base count : Nat} (order : mark ≤ base)
    (valid : HeapInvariant h (base + count)) (closed : RegionClosed h mark base (base + count)) :
    HeapInvariant (compactHeap h mark base count) (mark + count) :=
  ⟨compactHeap_ordered order valid.ordered closed, compactHeap_prefix order valid.filled,
    compactHeap_fresh h mark base count⟩

theorem compactHeap_layout {h : Heap} {m : Memory} {mark base count : Nat}
    (order : mark ≤ base) (ordered : HeapOrdered h) (staged : StagedLayout m h mark base count) :
    SourceLayout (move (2 * count) m (frontier mark) (frontier base)).memory
      (compactHeap h mark base count) := by
  intro a p q hc
  by_cases old : a < mark
  · rw [compactHeap_old h mark base count a old] at hc
    have children := heapOrdered_oldClosed ordered mark a p q old hc
    have fields := staged.1 a p q old hc
    have frame := move_old_fields count m mark base a old
    rw [mapPtr_old children.1, mapPtr_old children.2] at fields
    exact ⟨frame.1.trans fields.1, frame.2.trans fields.2⟩
  · by_cases bound : a < mark + count
    · have idx : a = mark + (a - mark) := by omega
      have hi : a - mark < count := by omega
      rw [idx, compactHeap_scratch h mark base count (a - mark) hi] at hc
      cases source : h (base + (a - mark)) with
      | none => simp [source] at hc
      | some cell =>
        rcases cell with ⟨u, v⟩
        have fields : (mapPtr (renumber mark base) u, mapPtr (renumber mark base) v) = (p, q) := by
          simpa [source, mapCell] using hc
        cases fields
        have words := staged.2 (a - mark) u v hi source
        have moved := move_scratch_fields count m mark base (a - mark) order hi
        rw [← idx] at moved
        exact ⟨moved.1.trans words.1, moved.2.trans words.2⟩
    · simp [compactHeap, old, bound] at hc

theorem compactHeap_represents {h : Heap} {mark base count : Nat} (order : mark ≤ base)
    (ordered : HeapOrdered h) {p v} (tree : RegionRep h mark base count p v) :
    Represents (compactHeap h mark base count) (mapPtr (renumber mark base) p) v := by
  induction tree with
  | atom s => exact .atom s
  | @old a p q x y ha hc hp hq ihp ihq =>
    have children := heapOrdered_oldClosed ordered mark a p q ha hc
    rw [mapPtr_old children.1] at ihp
    rw [mapPtr_old children.2] at ihq
    simp only [mapPtr, renumber_old mark base a ha]
    exact .cons (by rw [compactHeap_old h mark base count a ha]; exact hc) ihp ihq
  | @scratch i p q x y hi hc hp hq ihp ihq =>
    simp only [mapPtr, renumber_scratch mark base i order]
    apply Represents.cons _ ihp ihq
    rw [compactHeap_scratch h mark base count i hi]
    simp [hc, mapCell]

theorem compactHeap_root_live {mark base count : Nat} {p : Ptr}
    (allowed : Allowed mark base (base + count) p) :
    OldPtr (mark + count) (mapPtr (renumber mark base) p) := by
  cases p with
  | atom => trivial
  | cell a =>
    change a < mark ∨ (base ≤ a ∧ a < base + count) at allowed
    change renumber mark base a < mark + count
    unfold renumber
    split <;> omega

theorem compactHeap_oldAgree (h : Heap) (mark base count : Nat) :
    OldAgree h (compactHeap h mark base count) mark :=
  fun a ha => compactHeap_old h mark base count a ha

end SectorLisp.C

#print axioms SectorLisp.C.compactHeap_invariant
#print axioms SectorLisp.C.compactHeap_layout
#print axioms SectorLisp.C.compactHeap_represents
#print axioms SectorLisp.C.compactHeap_oldAgree
