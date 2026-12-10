import SectorLisp.X86.GcLispBoundary

namespace SectorLisp

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

/-- The logical copier's actual sequential writes preserve allocation density
and freshness, including the complete unallocated suffix. -/
theorem copy_heap_layout {src : Heap} {mark fuel h next p r}
    (hr : copy src mark fuel h next p = some r)
    (filled : HeapPrefix h next) (fresh : FreshFrom h next) :
    HeapPrefix r.heap r.next ∧ FreshFrom r.heap r.next := by
  induction fuel generalizing h next p r with
  | zero => simp [copy] at hr
  | succ fuel ih =>
    cases p with
    | atom s =>
      simp only [copy, Option.some.injEq] at hr
      cases hr
      exact ⟨filled,fresh⟩
    | cell a =>
      by_cases ha : a < mark
      · simp only [copy, if_pos ha, Option.some.injEq] at hr
        cases hr
        exact ⟨filled,fresh⟩
      · cases hc : src a with
        | none => simp [copy, ha, hc] at hr
        | some cell =>
          rcases cell with ⟨p, q⟩
          cases hp : copy src mark fuel h next p with
          | none => simp [copy, ha, hc, hp] at hr
          | some rp =>
            cases hq : copy src mark fuel rp.heap rp.next q with
            | none => simp [copy, ha, hc, hp, hq] at hr
            | some rq =>
              by_cases hf : rq.heap rq.next = none ∧ mark ≤ rq.next
              · simp only [copy, if_neg ha, hc, hp, hq, if_pos hf,
                  Option.some.injEq] at hr
                cases hr
                obtain ⟨filledP,freshP⟩ := ih hp filled fresh
                obtain ⟨filledQ,freshQ⟩ := ih hq filledP freshP
                exact ⟨heapPrefix_write filledQ rp.root rq.root, freshFrom_write freshQ (rp.root,rq.root)⟩
              · simp [copy, ha, hc, hp, hq, hf] at hr

/-- All three heap invariants are derived from successful logical execution. -/
theorem copy_heap_invariant {src h : Heap} {mark next fuel : Nat} {p : Ptr} {r : CopyResult}
    (run : copy src mark fuel h next p = some r)
    (valid : HeapInvariant h next) (order : mark ≤ next) : HeapInvariant r.heap r.next := by
  have ordered := (copy_heap_ordered run valid.ordered order).1
  obtain ⟨filled,fresh⟩ := copy_heap_layout run valid.filled valid.fresh
  exact ⟨ordered,filled,fresh⟩

/-- The exact compacted heap is a valid Lisp allocation state. This reuses
logical compaction only; it makes no assumption about C physical word memory. -/
theorem copy_compact_heap_invariant {src : Heap} {mark base fuel : Nat} {p : Ptr} {r : CopyResult}
    (run : copy src mark fuel src base p = some r)
    (valid : HeapInvariant src base) (order : mark ≤ base) :
    HeapInvariant (C.compactHeap r.heap mark base (r.next-base)) (mark+(r.next-base)) := by
  have copied := copy_heap_invariant run valid order
  have region := C.copy_region_invariant run
    (C.regionClosed_initial (heapOrdered_oldClosed valid.ordered mark)) order (Nat.le_refl _)
  have nextEq : base+(r.next-base)=r.next := by have := region.1; omega
  have copiedCount : HeapInvariant r.heap (base+(r.next-base)) := by rw [nextEq]; exact copied
  have closedCount : C.RegionClosed r.heap mark base (base+(r.next-base)) := by
    rw [nextEq]; exact region.2.1
  exact C.compactHeap_invariant order copiedCount closedCount

end SectorLisp

#print axioms SectorLisp.copy_heap_layout
#print axioms SectorLisp.copy_heap_invariant
#print axioms SectorLisp.copy_compact_heap_invariant
