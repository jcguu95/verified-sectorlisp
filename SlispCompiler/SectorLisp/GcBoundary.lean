import SectorLisp.HeapCompact
import SectorLisp.GcFinite

namespace SectorLisp.C

/-- Strengthen the collector summary with the evaluator's whole-heap invariant.
The proof covers both orders independently at every node. -/
theorem mixed_gc_heapInvariant {src : Heap} {mark base : Nat}
    (bound : SourceBound src base) (closed : OldClosed src mark) (order : mark ≤ base)
    {p v} (hv : Represents src p v) {m : Memory} {h : Heap} {next : Nat}
    (hn : base ≤ next) (state : HeapState src mark base m h next)
    (valid : HeapInvariant h next) {out events peak}
    (run : GcRun mark (frontier mark - frontier base) m (frontier next) (encodePtr p)
      out events peak) :
    ∃ r, RunSummary src mark base h next v out peak r ∧ HeapInvariant r.heap r.next := by
  induction hv generalizing m h next out events peak with
  | atom s =>
    have stop : frontier mark ≤ encodePtr (.atom s) := by
      change frontier mark ≤ (s : Int)
      unfold frontier
      omega
    obtain ⟨rfl, _, rfl⟩ := gcRun_stops run stop
    exact ⟨⟨h, next, .atom s⟩, stopped_summary closed state (.atom s) trivial, valid⟩
  | @cons a p q x y hc hp hq ihp ihq =>
    by_cases ha : a < mark
    · have stop : frontier mark ≤ encodePtr (.cell a) := by
        change frontier mark ≤ cellAddress a
        have := new_cell_test a mark
        omega
      obtain ⟨rfl, _, rfl⟩ := gcRun_stops run stop
      exact ⟨⟨h, next, .cell a⟩, stopped_summary closed state (.cons hc hp hq) ha, valid⟩
    · have test : encodePtr (.cell a) < frontier mark := (new_cell_test a mark).2 (by omega)
      rcases gcRun_copies run test with left | right
      · obtain ⟨op, oq, ep, eq, dp, dq, runp, runq, output, trace, height⟩ := left
        have car : m (encodePtr (.cell a)) = encodePtr p := (state.source a p q hc).1
        rw [car] at runp
        obtain ⟨rp, sp, vp⟩ := ihp hn state valid runp
        have hnp : base ≤ rp.next := by have := sp.lower; omega
        have cdr : op.memory (encodePtr (.cell a) + 1) = encodePtr q := (sp.state.source a p q hc).2
        rw [cdr, summary_cx sp] at runq
        obtain ⟨rq, sq, vq⟩ := ihq hnp sp.state vp runq
        have hnq : base ≤ rq.next := by have := sq.lower; omega
        refine ⟨⟨write rq.heap rq.next (rp.root, rq.root), rq.next + 1, .cell rq.next⟩, ?_, ?_⟩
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
      · obtain ⟨op, oq, ep, eq, dp, dq, runq, runp, output, trace, height⟩ := right
        have cdr : m (encodePtr (.cell a) + 1) = encodePtr q := (state.source a p q hc).2
        rw [cdr] at runq
        obtain ⟨rq, sq, vq⟩ := ihq hn state valid runq
        have hnq : base ≤ rq.next := by have := sq.lower; omega
        have car : oq.memory (encodePtr (.cell a)) = encodePtr p := (sq.state.source a p q hc).1
        rw [car, summary_cx sq] at runp
        obtain ⟨rp, sp, vp⟩ := ihp hnq sq.state vq runp
        have hnp : base ≤ rp.next := by have := sp.lower; omega
        refine ⟨⟨write rp.heap rp.next (rp.root, rq.root), rp.next + 1, .cell rp.next⟩, ?_, ?_⟩
        · rw [output, height, summary_cx sp, summary_root sp, summary_root sq]
          apply finish_summary bound order hnp sp.state
            (extends_trans sq.extension sp.extension) (by have := sq.lower; have := sp.lower; omega)
            (by have := sq.upper; have := sp.upper; omega)
            sp.allowed (allowed_mono sp.lower sq.allowed)
            sp.tree (represents_mono sp.extension sq.tree)
          simpa only [Nat.max_comm] using peak_cons_bound sp.depth_bound sq.depth_bound
        · exact heapInvariant_write vp (allowed_oldPtr order hnp sp.allowed)
            (allowed_oldPtr order hnp (allowed_mono sp.lower sq.allowed))

/-- Establish a complete post-collection source heap for subsequent evaluation.
Old references remain valid; only the result's new reachable cells survive. -/
theorem gc_boundary_invariant {src : Heap} {mark base : Nat} {m : Memory}
    (valid : HeapInvariant src base) (source : SourceLayout m src) (order : mark ≤ base)
    {p v} (hv : Represents src p v) {out events peak}
    (run : GcRun mark (frontier mark - frontier base) m (frontier base) (encodePtr p)
      out events peak) :
    ∃ h' next' root' count,
      out.cx = frontier (base + count) ∧ next' = mark + count ∧
      out.root = encodePtr root' ∧
      SourceLayout (move (2 * count) out.memory (frontier mark) (frontier base)).memory h' ∧
      HeapInvariant h' next' ∧ OldPtr next' root' ∧ Represents h' root' v ∧
      OldAgree src h' mark ∧
      (∀ q w, OldPtr mark q → Represents src q w → Represents h' q w) ∧ count ≤ v.cells := by
  have closed := heapOrdered_oldClosed valid.ordered mark
  obtain ⟨r, s, vr⟩ := mixed_gc_heapInvariant (sourceBound_of_fresh valid.fresh) closed order
    hv (Nat.le_refl _) (initial_heapState source closed valid.fresh) valid run
  have countEq : base + (r.next - base) = r.next := by have := s.lower; omega
  have validR : HeapInvariant r.heap (base + (r.next - base)) := by rw [countEq]; exact vr
  have closedR : RegionClosed r.heap mark base (base + (r.next - base)) := by
    rw [countEq]
    exact s.state.closed
  have allowedR : Allowed mark base (base + (r.next - base)) r.root := by
    rw [countEq]
    exact s.allowed
  let h' := compactHeap r.heap mark base (r.next - base)
  let root' := mapPtr (renumber mark base) r.root
  have agree : OldAgree src h' mark := by
    intro a ha
    exact (compactHeap_oldAgree r.heap mark base (r.next - base) a ha).trans (s.state.agree a ha)
  refine ⟨h', mark + (r.next - base), root', r.next - base, ?_, rfl, summary_root s,
    compactHeap_layout order vr.ordered s.state.staged,
    compactHeap_invariant order validR closedR, compactHeap_root_live allowedR,
    compactHeap_represents order vr.ordered
      (regionRep_of_represents s.state.closed s.lower s.tree s.allowed), agree, ?_, ?_⟩
  · rw [countEq]
    exact summary_cx s
  · intro q w old tree
    exact represents_old closed agree tree old
  · have := s.upper
    omega

/-- Successful bounded policy execution restores all invariants needed by the
next evaluator step and every caller root older than the saved mark. -/
theorem policy_gc_restores (choose : OrderPolicy) {src : Heap} {mark base fuel : Nat}
    {m : Memory} {p v} (valid : HeapInvariant src base) (source : SourceLayout m src)
    (order : mark ≤ base) (hv : Represents src p v) (hf : v.depth < fuel)
    (capacity : base + v.cells ≤ 8192) (atoms : AtomsFit32 v)
    (frameBytes availableBytes : Nat) (stack : frameBytes * (v.depth + 1) ≤ availableBytes) :
    ∃ out events peak h' next' root' count,
      wordGcPolicy choose mark (frontier mark - frontier base) fuel [] m (frontier base)
        (encodePtr p) = some out ∧
      CheckedGcRun mark (frontier mark - frontier base) m (frontier base) (encodePtr p)
        out events peak ∧
      SourceLayout (move (2 * count) out.memory (frontier mark) (frontier base)).memory h' ∧
      HeapInvariant h' next' ∧ OldPtr next' root' ∧ out.root = encodePtr root' ∧
      Represents h' root' v ∧ OldAgree src h' mark ∧
      (∀ q w, OldPtr mark q → Represents src q w → Represents h' q w) ∧
      Events32 events ∧
      (∀ event, event ∈ events → -16384 ≤ event.address ∧ event.address < 16384) ∧
      frameBytes * peak ≤ availableBytes ∧ next' = mark + count ∧
      count ≤ v.cells ∧ next' ≤ 8192 := by
  have closed := heapOrdered_oldClosed valid.ordered mark
  obtain ⟨out, events, peak, next, exec, checked, ints, cxSafe, rootSafe, ram, budget,
    cx, lower, upper, tree⟩ :=
    policy_gc_finite choose source closed order valid.fresh hv hf capacity atoms
      frameBytes availableBytes stack
  obtain ⟨h', next', root', count, scratch, final, root, layout, valid', live, tree', agree,
    roots, size⟩ := gc_boundary_invariant valid source order hv (checked_gc_erases checked)
  exact ⟨out, events, peak, h', next', root', count, exec, checked, layout, valid', live,
    root, tree', agree, roots, ints, ram, budget, final, size, by omega⟩

end SectorLisp.C

#print axioms SectorLisp.C.mixed_gc_heapInvariant
#print axioms SectorLisp.C.gc_boundary_invariant
#print axioms SectorLisp.C.policy_gc_restores
