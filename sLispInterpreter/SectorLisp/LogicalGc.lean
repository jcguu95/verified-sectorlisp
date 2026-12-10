import SectorLisp.GcBoundary

namespace SectorLisp

/-- Pure heap operations for the same collector. The source remains immutable;
recursive order and the exact destination allocation identities are observable.
Constructors assume no representation, layout or preservation result. -/
inductive LogicalGc (src : Heap) (mark : Nat) : Heap → Nat → Ptr → CopyResult → Prop where
  | atom (h next s) : LogicalGc src mark h next (.atom s) ⟨h, next, .atom s⟩
  | old (h next a) : a < mark → LogicalGc src mark h next (.cell a) ⟨h, next, .cell a⟩
  | carFirst {h next a p q rp rq} : mark ≤ a → src a = some (p, q) →
      LogicalGc src mark h next p rp → LogicalGc src mark rp.heap rp.next q rq →
      LogicalGc src mark h next (.cell a)
        ⟨write rq.heap rq.next (rp.root, rq.root), rq.next + 1, .cell rq.next⟩
  | cdrFirst {h next a p q rp rq} : mark ≤ a → src a = some (p, q) →
      LogicalGc src mark h next q rq → LogicalGc src mark rq.heap rq.next p rp →
      LogicalGc src mark h next (.cell a)
        ⟨write rp.heap rp.next (rp.root, rq.root), rp.next + 1, .cell rp.next⟩

namespace C

/-- Collection is explicit in the heap-aware language semantics, so its changes
of cons identity cannot be erased by an abstract tree equality. -/
inductive HeapCollect (mark : Nat) : Heap → Nat → Ptr → Heap → Nat → Ptr → Prop where
  | run {h base p r} : LogicalGc h mark h base p r →
      HeapCollect mark h base p (compactHeap r.heap mark base (r.next - base))
        (mark + (r.next - base)) (mapPtr (renumber mark base) r.root)

theorem mixed_gc_logical {src : Heap} {mark base : Nat}
    (bound : SourceBound src base) (closed : OldClosed src mark) (order : mark ≤ base)
    {p v} (hv : Represents src p v) {m : Memory} {h : Heap} {next : Nat}
    (hn : base ≤ next) (state : HeapState src mark base m h next)
    (valid : HeapInvariant h next) {out events peak}
    (run : GcRun mark (frontier mark - frontier base) m (frontier next) (encodePtr p)
      out events peak) :
    ∃ r, RunSummary src mark base h next v out peak r ∧ HeapInvariant r.heap r.next ∧ LogicalGc src mark h next p r := by
  induction hv generalizing m h next out events peak with
  | atom s =>
    have stop : frontier mark ≤ encodePtr (.atom s) := by
      change frontier mark ≤ (s : Int)
      unfold frontier
      omega
    obtain ⟨rfl, _, rfl⟩ := gcRun_stops run stop
    exact ⟨⟨h, next, .atom s⟩, stopped_summary closed state (.atom s) trivial, valid, .atom h next s⟩
  | @cons a p q x y hc hp hq ihp ihq =>
    by_cases ha : a < mark
    · have stop : frontier mark ≤ encodePtr (.cell a) := by
        change frontier mark ≤ cellAddress a
        have := new_cell_test a mark
        omega
      obtain ⟨rfl, _, rfl⟩ := gcRun_stops run stop
      exact ⟨⟨h, next, .cell a⟩, stopped_summary closed state (.cons hc hp hq) ha, valid, .old h next a ha⟩
    · have test : encodePtr (.cell a) < frontier mark := (new_cell_test a mark).2 (by omega)
      rcases gcRun_copies run test with left | right
      · obtain ⟨op, oq, ep, eq, dp, dq, runp, runq, output, trace, height⟩ := left
        have car : m (encodePtr (.cell a)) = encodePtr p := (state.source a p q hc).1
        rw [car] at runp
        obtain ⟨rp, sp, vp, lp⟩ := ihp hn state valid runp
        have hnp : base ≤ rp.next := by have := sp.lower; omega
        have cdr : op.memory (encodePtr (.cell a) + 1) = encodePtr q := (sp.state.source a p q hc).2
        rw [cdr, summary_cx sp] at runq
        obtain ⟨rq, sq, vq, lq⟩ := ihq hnp sp.state vp runq
        have hnq : base ≤ rq.next := by have := sq.lower; omega
        refine ⟨⟨write rq.heap rq.next (rp.root, rq.root), rq.next + 1, .cell rq.next⟩, ?_, ?_, ?_⟩
        · rw [output, height, summary_cx sq, summary_root sp, summary_root sq]
          apply finish_summary bound order hnq sq.state
            (extends_trans sp.extension sq.extension) (by have := sp.lower; have := sq.lower; omega)
            (by have := sp.upper; have := sq.upper; omega)
            (allowed_mono sq.lower sp.allowed) sq.allowed
            (represents_mono sq.extension sp.tree) sq.tree
            (peak_cons_bound sp.depth_bound sq.depth_bound)
        · exact heapInvariant_write vq
            (allowed_oldPtr order hnq (allowed_mono sq.lower sp.allowed))
            (allowed_oldPtr order hnq sq.allowed)
        · exact .carFirst (by omega) hc lp lq
      · obtain ⟨op, oq, ep, eq, dp, dq, runq, runp, output, trace, height⟩ := right
        have cdr : m (encodePtr (.cell a) + 1) = encodePtr q := (state.source a p q hc).2
        rw [cdr] at runq
        obtain ⟨rq, sq, vq, lq⟩ := ihq hn state valid runq
        have hnq : base ≤ rq.next := by have := sq.lower; omega
        have car : oq.memory (encodePtr (.cell a)) = encodePtr p := (sq.state.source a p q hc).1
        rw [car, summary_cx sq] at runp
        obtain ⟨rp, sp, vp, lp⟩ := ihp hnq sq.state vq runp
        have hnp : base ≤ rp.next := by have := sp.lower; omega
        refine ⟨⟨write rp.heap rp.next (rp.root, rq.root), rp.next + 1, .cell rp.next⟩, ?_, ?_, ?_⟩
        · rw [output, height, summary_cx sp, summary_root sp, summary_root sq]
          apply finish_summary bound order hnp sp.state
            (extends_trans sq.extension sp.extension) (by have := sq.lower; have := sp.lower; omega)
            (by have := sq.upper; have := sp.upper; omega)
            sp.allowed (allowed_mono sp.lower sq.allowed)
            sp.tree (represents_mono sp.extension sq.tree)
          simpa only [Nat.max_comm] using peak_cons_bound sp.depth_bound sq.depth_bound
        · exact heapInvariant_write vp (allowed_oldPtr order hnp sp.allowed)
            (allowed_oldPtr order hnp (allowed_mono sp.lower sq.allowed))
        · exact .cdrFirst (by omega) hc lq lp

/-- The concrete collector and epilogue implement a language-level collection
with the same root identity and full output heap encoding. -/
theorem word_gc_heapCollect {src : Heap} {mark base : Nat} {m : Memory}
    (valid : HeapInvariant src base) (source : SourceLayout m src) (order : mark ≤ base)
    {p v} (hv : Represents src p v) {out events peak}
    (run : GcRun mark (frontier mark - frontier base) m (frontier base) (encodePtr p)
      out events peak) :
    ∃ h' next' root' count,
      HeapCollect mark src base p h' next' root' ∧ out.root = encodePtr root' ∧
      out.cx = frontier (base + count) ∧ next' = mark + count ∧
      SourceLayout (move (2 * count) out.memory (frontier mark) (frontier base)).memory h' ∧
      HeapInvariant h' next' ∧ OldPtr next' root' ∧ Represents h' root' v ∧
      OldAgree src h' mark ∧ count ≤ v.cells := by
  have closed := heapOrdered_oldClosed valid.ordered mark
  obtain ⟨r, s, vr, logical⟩ := mixed_gc_logical (sourceBound_of_fresh valid.fresh) closed order
    hv (Nat.le_refl _) (initial_heapState source closed valid.fresh) valid run
  have countEq : base + (r.next - base) = r.next := by have := s.lower; omega
  have validR : HeapInvariant r.heap (base + (r.next - base)) := by rw [countEq]; exact vr
  have closedR : RegionClosed r.heap mark base (base + (r.next - base)) := by
    rw [countEq]; exact s.state.closed
  have allowedR : Allowed mark base (base + (r.next - base)) r.root := by
    rw [countEq]; exact s.allowed
  refine ⟨compactHeap r.heap mark base (r.next - base), mark + (r.next - base),
    mapPtr (renumber mark base) r.root, r.next - base, .run logical, summary_root s, ?_, rfl,
    compactHeap_layout order vr.ordered s.state.staged,
    compactHeap_invariant order validR closedR, compactHeap_root_live allowedR,
    compactHeap_represents order vr.ordered
      (regionRep_of_represents s.state.closed s.lower s.tree s.allowed), ?_, ?_⟩
  · rw [countEq]; exact summary_cx s
  · intro a ha
    exact (compactHeap_oldAgree r.heap mark base (r.next - base) a ha).trans (s.state.agree a ha)
  · have := s.upper; omega

end C
end SectorLisp

#print axioms SectorLisp.C.mixed_gc_logical
#print axioms SectorLisp.C.word_gc_heapCollect
