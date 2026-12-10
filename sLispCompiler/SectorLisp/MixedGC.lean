import SectorLisp.GcTrace

namespace SectorLisp.C

/-- Inductive shadow-heap invariant used to prove the live-word execution.
Source words are raw; scratch words already contain compacted pointers. -/
structure HeapState (src : Heap) (mark base : Nat) (m : Memory) (h : Heap) (next : Nat) : Prop where
  source : SourceLayout m src
  staged : StagedLayout m h mark base (next - base)
  fresh : FreshFrom h next
  agree : OldAgree src h mark
  closed : RegionClosed h mark base next

structure RunSummary (src : Heap) (mark base : Nat) (h : Heap) (next : Nat)
    (v : Value) (out : GcResult) (peak : Nat) (r : CopyResult) : Prop where
  physical : out = physicalResult mark base out.memory r
  state : HeapState src mark base out.memory r.heap r.next
  extension : Extends h r.heap
  lower : next ≤ r.next
  upper : r.next ≤ next + v.cells
  allowed : Allowed mark base r.next r.root
  tree : Represents r.heap r.root v
  depth_bound : peak ≤ v.depth + 1

theorem summary_cx {src mark base h next v out peak r}
    (s : RunSummary src mark base h next v out peak r) : out.cx = frontier r.next := by
  simpa only [physicalResult] using congrArg GcResult.cx s.physical

theorem summary_root {src mark base h next v out peak r}
    (s : RunSummary src mark base h next v out peak r) :
    out.root = encodePtr (mapPtr (renumber mark base) r.root) := by
  simpa only [physicalResult] using congrArg GcResult.root s.physical

theorem initial_heapState {src : Heap} {mark base : Nat} {m : Memory}
    (source : SourceLayout m src) (closed : OldClosed src mark) (fresh : FreshFrom src base) :
    HeapState src mark base m src base :=
  ⟨source, initial_staged source closed, fresh, fun _ _ => rfl, regionClosed_initial closed⟩

theorem heapState_write {src : Heap} {mark base next : Nat} {m : Memory} {h : Heap}
    (bound : SourceBound src base) (order : mark ≤ base) (hn : base ≤ next)
    (state : HeapState src mark base m h next) (p q : Ptr)
    (hp : Allowed mark base (next + 1) p) (hq : Allowed mark base (next + 1) q) :
    HeapState src mark base
      (consWords m next (encodePtr (mapPtr (renumber mark base) p))
        (encodePtr (mapPtr (renumber mark base) q)))
      (write h next (p, q)) (next + 1) := by
  refine ⟨consWords_source bound hn state.source _ _,
    consWords_staged state.staged order hn p q, freshFrom_write state.fresh _, ?_,
    regionClosed_write state.closed order hn hp hq⟩
  intro a ha
  have ne : a ≠ next := by omega
  simp only [write, if_neg ne]
  exact state.agree a ha

theorem stopped_summary {src : Heap} {mark base h next p v} {m : Memory}
    (closed : OldClosed src mark) (state : HeapState src mark base m h next)
    (hv : Represents src p v) (old : OldPtr mark p) :
    RunSummary src mark base h next v ⟨m, frontier next, encodePtr p⟩ 1 ⟨h, next, p⟩ := by
  refine ⟨?_, state, extends_refl _, Nat.le_refl _, ?_, ?_,
    represents_old closed state.agree hv old, by omega⟩
  · simp only [physicalResult, mapPtr_old old]
  · change next ≤ next + v.cells
    omega
  · cases p with
    | atom s => trivial
    | cell a => exact Or.inl old

/-- One allocation step of the proof. The operational relation itself contains
only guards, calls and stores; these semantic premises come from subproofs. -/
theorem finish_summary {src : Heap} {mark base : Nat} {h : Heap} {next n : Nat}
    {m : Memory} {kHeap : Heap} {p q : Ptr} {x y : Value} {peak : Nat}
    (bound : SourceBound src base) (order : mark ≤ base) (hn : base ≤ n)
    (state : HeapState src mark base m kHeap n)
    (extension : Extends h kHeap) (lower : next ≤ n)
    (upper : n ≤ next + x.cells + y.cells)
    (hp : Allowed mark base n p) (hq : Allowed mark base n q)
    (vp : Represents kHeap p x) (vq : Represents kHeap q y)
    (height : peak ≤ (Value.cons x y).depth + 1) :
    RunSummary src mark base h next (.cons x y)
      (wordCons m (frontier n) (encodePtr (mapPtr (renumber mark base) p))
        (encodePtr (mapPtr (renumber mark base) q)) (frontier mark - frontier base)) peak
      ⟨write kHeap n (p, q), n + 1, .cell n⟩ := by
  let written := consWords m n (encodePtr (mapPtr (renumber mark base) p))
    (encodePtr (mapPtr (renumber mark base) q))
  have adjusted : cellAddress n + (frontier mark - frontier base) =
      cellAddress (renumber mark base n) := by
    have idx : n = base + (n - base) := by omega
    rw [idx, preadjust_pointer, renumber_scratch _ _ _ order]
  rw [wordCons_frontier]
  simp only [adjusted]
  have fresh := state.fresh n (Nat.le_refl _)
  have extensionWrite := write_extends fresh (p, q)
  refine ⟨?_, heapState_write bound order hn state p q
    (allowed_mono (by omega) hp) (allowed_mono (by omega) hq),
    extends_trans extension extensionWrite, ?_, ?_, ?_, ?_, height⟩
  · rfl
  · change next ≤ n + 1
    omega
  · change n + 1 ≤ next + (Value.cons x y).cells
    simp only [Value.cells]
    omega
  · change n < mark ∨ (base ≤ n ∧ n < n + 1)
    exact Or.inr ⟨hn, by omega⟩
  · exact .cons (write_here kHeap n (p, q))
      (represents_mono extensionWrite vp) (represents_mono extensionWrite vq)

theorem peak_cons_bound {x y : Value} {dp dq : Nat}
    (hp : dp ≤ x.depth + 1) (hq : dq ≤ y.depth + 1) :
    max dp dq + 1 ≤ (Value.cons x y).depth + 1 := by
  have hx := Nat.le_max_left x.depth y.depth
  have hy := Nat.le_max_right x.depth y.depth
  have hm : max dp dq ≤ max x.depth y.depth + 1 := Nat.max_le.mpr ⟨by omega, by omega⟩
  simp only [Value.depth]
  omega

/-- Every finite live-word execution, allowing independent argument-order
choices, establishes source preservation, a staged closed output region, tree
preservation, an allocation bound and a recursive-depth bound. -/
theorem mixed_gc_refines {src : Heap} {mark base : Nat}
    (bound : SourceBound src base) (closed : OldClosed src mark) (order : mark ≤ base)
    {p v} (hv : Represents src p v) {m : Memory} {h : Heap} {next : Nat}
    (hn : base ≤ next) (state : HeapState src mark base m h next)
    {out events peak}
    (run : GcRun mark (frontier mark - frontier base) m (frontier next) (encodePtr p)
      out events peak) :
    ∃ r, RunSummary src mark base h next v out peak r := by
  induction hv generalizing m h next out events peak with
  | atom s =>
    have stop : frontier mark ≤ encodePtr (.atom s) := by
      change frontier mark ≤ (s : Int)
      unfold frontier
      omega
    obtain ⟨rfl, _, rfl⟩ := gcRun_stops run stop
    exact ⟨⟨h, next, .atom s⟩, stopped_summary closed state (.atom s) trivial⟩
  | @cons a p q x y hc hp hq ihp ihq =>
    by_cases ha : a < mark
    · have stop : frontier mark ≤ encodePtr (.cell a) := by
        change frontier mark ≤ cellAddress a
        have test := new_cell_test a mark
        omega
      obtain ⟨rfl, _, rfl⟩ := gcRun_stops run stop
      exact ⟨⟨h, next, .cell a⟩, stopped_summary closed state (.cons hc hp hq) ha⟩
    · have test : encodePtr (.cell a) < frontier mark := (new_cell_test a mark).2 (by omega)
      rcases gcRun_copies run test with left | right
      · obtain ⟨op, oq, ep, eq, dp, dq, runp, runq, output, trace, height⟩ := left
        have car : m (encodePtr (.cell a)) = encodePtr p := (state.source a p q hc).1
        rw [car] at runp
        obtain ⟨rp, sp⟩ := ihp hn state runp
        have cdr : op.memory (encodePtr (.cell a) + 1) = encodePtr q := (sp.state.source a p q hc).2
        rw [cdr, summary_cx sp] at runq
        obtain ⟨rq, sq⟩ := ihq (by have := sp.lower; omega) sp.state runq
        refine ⟨⟨write rq.heap rq.next (rp.root, rq.root), rq.next + 1, .cell rq.next⟩, ?_⟩
        rw [output, height, summary_cx sq, summary_root sp, summary_root sq]
        apply finish_summary bound order (by have := sp.lower; have := sq.lower; omega) sq.state
          (extends_trans sp.extension sq.extension) (by have := sp.lower; have := sq.lower; omega)
          (by have := sp.upper; have := sq.upper; omega)
          (allowed_mono sq.lower sp.allowed) sq.allowed
          (represents_mono sq.extension sp.tree) sq.tree
          (peak_cons_bound sp.depth_bound sq.depth_bound)
      · obtain ⟨op, oq, ep, eq, dp, dq, runq, runp, output, trace, height⟩ := right
        have cdr : m (encodePtr (.cell a) + 1) = encodePtr q := (state.source a p q hc).2
        rw [cdr] at runq
        obtain ⟨rq, sq⟩ := ihq hn state runq
        have car : oq.memory (encodePtr (.cell a)) = encodePtr p := (sq.state.source a p q hc).1
        rw [car, summary_cx sq] at runp
        obtain ⟨rp, sp⟩ := ihp (by have := sq.lower; omega) sq.state runp
        refine ⟨⟨write rp.heap rp.next (rp.root, rq.root), rp.next + 1, .cell rp.next⟩, ?_⟩
        rw [output, height, summary_cx sp, summary_root sp, summary_root sq]
        apply finish_summary bound order (by have := sq.lower; have := sp.lower; omega) sp.state
          (extends_trans sq.extension sp.extension) (by have := sq.lower; have := sp.lower; omega)
          (by have := sq.upper; have := sp.upper; omega)
          sp.allowed (allowed_mono sp.lower sq.allowed)
          sp.tree (represents_mono sp.extension sq.tree)
        simpa only [Nat.max_comm] using peak_cons_bound sp.depth_bound sq.depth_bound

/-- Universal post-move tree theorem for the nondeterministic execution relation. -/
theorem mixed_gc_then_move {src : Heap} {mark base : Nat} {m : Memory} {p v out events peak}
    (source : SourceLayout m src) (closed : OldClosed src mark) (order : mark ≤ base)
    (fresh : FreshFrom src base) (hv : Represents src p v)
    (run : GcRun mark (frontier mark - frontier base) m (frontier base) (encodePtr p)
      out events peak) :
    ∃ next, out.cx = frontier next ∧ base ≤ next ∧ next ≤ base + v.cells ∧
      peak ≤ v.depth + 1 ∧
      CRepresents (move (2 * (next - base)) out.memory (frontier mark) (frontier base)).memory
        out.root v := by
  obtain ⟨r, summary⟩ := mixed_gc_refines (sourceBound_of_fresh fresh) closed order hv
    (Nat.le_refl _) (initial_heapState source closed fresh) run
  refine ⟨r.next, summary_cx summary, summary.lower, summary.upper, summary.depth_bound, ?_⟩
  rw [summary_root summary]
  exact staging_preserves out.memory r.heap mark base (r.next - base) order summary.state.staged
    (regionRep_of_represents summary.state.closed summary.lower summary.tree summary.allowed)

end SectorLisp.C

#print axioms SectorLisp.C.mixed_gc_refines
#print axioms SectorLisp.C.mixed_gc_then_move
