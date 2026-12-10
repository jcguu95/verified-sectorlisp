import SectorLisp.MixedGC

namespace SectorLisp.C

def AccessRange (low : Int) (events : List Access) : Prop :=
  ∀ event, event ∈ events → low ≤ event.address ∧ event.address < 0

theorem accessRange_nil (low : Int) : AccessRange low [] := by
  intro event h
  cases h

theorem accessRange_cons {low : Int} {event : Access} {events : List Access}
    (head : low ≤ event.address ∧ event.address < 0) (tail : AccessRange low events) :
    AccessRange low (event :: events) := by
  intro e he
  rcases List.mem_cons.mp he with rfl | ht
  · exact head
  · exact tail e ht

theorem accessRange_append {low : Int} {xs ys : List Access}
    (hx : AccessRange low xs) (hy : AccessRange low ys) : AccessRange low (xs ++ ys) := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · exact hx e h
  · exact hy e h

theorem accessRange_mono {lo hi : Int} {events : List Access}
    (order : lo ≤ hi) (range : AccessRange hi events) : AccessRange lo events := by
  intro e he
  have h := range e he
  exact ⟨by omega, h.2⟩

theorem consAccess_range (low cx p q : Int) (lower : low ≤ cx - 2) (upper : cx ≤ 0) :
    AccessRange low (consAccess cx p q) := by
  apply accessRange_cons (by simp only [Access.address]; omega)
  apply accessRange_cons (by simp only [Access.address]; omega)
  exact accessRange_nil _

theorem source_access_range {low : Int} {a base : Nat}
    (bound : a < base) (lower : low ≤ frontier base) :
    (low ≤ cellAddress a ∧ cellAddress a < 0) ∧
    (low ≤ cellAddress a + 1 ∧ cellAddress a + 1 < 0) := by
  unfold frontier cellAddress at *
  constructor <;> constructor <;> omega

/-- Every event address lies between the final allocation frontier and zero,
including source reads that occur after an earlier recursive call. -/
theorem mixed_gc_event_range {src : Heap} {mark base : Nat}
    (bound : SourceBound src base) (closed : OldClosed src mark) (order : mark ≤ base)
    {p v} (hv : Represents src p v) {m : Memory} {h : Heap} {next : Nat}
    (hn : base ≤ next) (state : HeapState src mark base m h next)
    {out events peak}
    (run : GcRun mark (frontier mark - frontier base) m (frontier next) (encodePtr p)
      out events peak) : AccessRange out.cx events := by
  induction hv generalizing m h next out events peak with
  | atom s =>
    have stop : frontier mark ≤ encodePtr (.atom s) := by
      change frontier mark ≤ (s : Int)
      unfold frontier
      omega
    obtain ⟨_, rfl, _⟩ := gcRun_stops run stop
    exact accessRange_nil _
  | @cons a p q x y hc hp hq ihp ihq =>
    by_cases ha : a < mark
    · have stop : frontier mark ≤ encodePtr (.cell a) := by
        change frontier mark ≤ cellAddress a
        have test := new_cell_test a mark
        omega
      obtain ⟨_, rfl, _⟩ := gcRun_stops run stop
      exact accessRange_nil _
    · have test : encodePtr (.cell a) < frontier mark := (new_cell_test a mark).2 (by omega)
      rcases gcRun_copies run test with left | right
      · obtain ⟨op, oq, ep, eq, dp, dq, runp, runq, output, trace, height⟩ := left
        have car : m (encodePtr (.cell a)) = encodePtr p := (state.source a p q hc).1
        rw [car] at runp
        obtain ⟨rp, sp⟩ := mixed_gc_refines bound closed order hp hn state runp
        have bp := ihp hn state runp
        have hnp : base ≤ rp.next := by have := sp.lower; omega
        have cdr : op.memory (encodePtr (.cell a) + 1) = encodePtr q := (sp.state.source a p q hc).2
        rw [cdr, summary_cx sp] at runq
        obtain ⟨rq, sq⟩ := mixed_gc_refines bound closed order hq hnp sp.state runq
        have bq := ihq hnp sp.state runq
        have cx : out.cx = frontier (rq.next + 1) := by
          rw [output, summary_cx sq, wordCons_frontier]
        have lower : out.cx ≤ frontier base := by
          rw [cx]
          have := sq.lower
          unfold frontier
          simp only [Int.natCast_add, Int.natCast_one]
          omega
        have read := source_access_range (bound a p q hc) lower
        have lowerp : out.cx ≤ op.cx := by
          rw [cx, summary_cx sp]
          have := sq.lower
          unfold frontier
          simp only [Int.natCast_add, Int.natCast_one]
          omega
        have lowerq : out.cx ≤ oq.cx - 2 := by
          rw [output]
          exact Int.le_refl _
        have upperq : oq.cx ≤ 0 := by rw [summary_cx sq]; unfold frontier; omega
        have bq' := accessRange_mono (by omega : out.cx ≤ oq.cx) bq
        rw [trace]
        simpa only [List.append_assoc] using
          accessRange_append
            (accessRange_cons (event := .read (encodePtr (.cell a)) (m (encodePtr (.cell a))))
              read.1 (accessRange_mono lowerp bp))
            (accessRange_append
              (accessRange_cons (event := .read (encodePtr (.cell a) + 1)
                (op.memory (encodePtr (.cell a) + 1))) read.2 bq')
              (consAccess_range out.cx oq.cx op.root oq.root lowerq upperq))
      · obtain ⟨op, oq, ep, eq, dp, dq, runq, runp, output, trace, height⟩ := right
        have cdr : m (encodePtr (.cell a) + 1) = encodePtr q := (state.source a p q hc).2
        rw [cdr] at runq
        obtain ⟨rq, sq⟩ := mixed_gc_refines bound closed order hq hn state runq
        have bq := ihq hn state runq
        have hnq : base ≤ rq.next := by have := sq.lower; omega
        have car : oq.memory (encodePtr (.cell a)) = encodePtr p := (sq.state.source a p q hc).1
        rw [car, summary_cx sq] at runp
        obtain ⟨rp, sp⟩ := mixed_gc_refines bound closed order hp hnq sq.state runp
        have bp := ihp hnq sq.state runp
        have cx : out.cx = frontier (rp.next + 1) := by
          rw [output, summary_cx sp, wordCons_frontier]
        have lower : out.cx ≤ frontier base := by
          rw [cx]
          have := sp.lower
          unfold frontier
          simp only [Int.natCast_add, Int.natCast_one]
          omega
        have read := source_access_range (bound a p q hc) lower
        have lowerq : out.cx ≤ oq.cx := by
          rw [cx, summary_cx sq]
          have := sp.lower
          unfold frontier
          simp only [Int.natCast_add, Int.natCast_one]
          omega
        have lowerp : out.cx ≤ op.cx - 2 := by rw [output]; exact Int.le_refl _
        have upperp : op.cx ≤ 0 := by rw [summary_cx sp]; unfold frontier; omega
        have bp' := accessRange_mono (by omega : out.cx ≤ op.cx) bp
        rw [trace]
        simpa only [List.append_assoc] using
          accessRange_append
            (accessRange_cons (event := .read (encodePtr (.cell a) + 1)
              (m (encodePtr (.cell a) + 1))) read.2 (accessRange_mono lowerq bq))
            (accessRange_append
              (accessRange_cons (event := .read (encodePtr (.cell a))
                (oq.memory (encodePtr (.cell a)))) read.1 bp')
              (consAccess_range out.cx op.cx op.root oq.root lowerp upperp))

/-- The actual C negative-half capacity suffices for every traced GC load/store. -/
theorem gc_run_ram_bounds {src : Heap} {mark base : Nat} {m : Memory} {p v out events peak}
    (source : SourceLayout m src) (closed : OldClosed src mark) (order : mark ≤ base)
    (fresh : FreshFrom src base) (hv : Represents src p v) (capacity : base + v.cells ≤ 8192)
    (run : GcRun mark (frontier mark - frontier base) m (frontier base) (encodePtr p)
      out events peak) :
    -16384 ≤ out.cx ∧ out.cx ≤ 0 ∧
      ∀ event, event ∈ events → -16384 ≤ event.address ∧ event.address < 16384 := by
  have state := initial_heapState source closed fresh
  have bound := sourceBound_of_fresh fresh
  obtain ⟨r, summary⟩ := mixed_gc_refines bound closed order hv (Nat.le_refl _) state run
  have range := mixed_gc_event_range bound closed order hv (Nat.le_refl _) state run
  have cx : -16384 ≤ out.cx ∧ out.cx ≤ 0 := by
    rw [summary_cx summary]
    have upper := summary.upper
    unfold frontier
    constructor <;> omega
  refine ⟨cx.1, cx.2, ?_⟩
  intro event he
  have h := range event he
  exact ⟨by omega, by omega⟩

theorem gcRun_peak_positive {mark k m cx x out events peak}
    (run : GcRun mark k m cx x out events peak) : 1 ≤ peak := by
  induction run with
  | done => omega
  | carFirst => omega
  | cdrFirst => omega

/-- Copied nodes leave room for a single primitive frame above the Gc caller. -/
theorem gcRun_primitive_frame_bound {mark k m cx x out events peak}
    (run : GcRun mark k m cx x out events peak) (test : x < frontier mark) : 2 ≤ peak := by
  rcases gcRun_copies run test with left | right
  · obtain ⟨op, oq, ep, eq, dp, dq, hp, hq, _, _, height⟩ := left
    have := gcRun_peak_positive hp
    have hm := Nat.le_max_left dp dq
    omega
  · obtain ⟨op, oq, ep, eq, dp, dq, hq, hp, _, _, height⟩ := right
    have := gcRun_peak_positive hq
    have hm := Nat.le_max_left dq dp
    omega

/-- Finite recursive-frame capacity. Per-frame bytes is an explicit ABI
parameter, not a verified compiler frame size. -/
theorem gc_run_stack_bytes {src : Heap} {mark base : Nat} {m : Memory} {p v out events peak}
    (source : SourceLayout m src) (closed : OldClosed src mark) (order : mark ≤ base)
    (fresh : FreshFrom src base) (hv : Represents src p v)
    (run : GcRun mark (frontier mark - frontier base) m (frontier base) (encodePtr p)
      out events peak) (frameBytes availableBytes : Nat)
    (capacity : frameBytes * (v.depth + 1) ≤ availableBytes) :
    frameBytes * peak ≤ availableBytes := by
  obtain ⟨r, summary⟩ := mixed_gc_refines (sourceBound_of_fresh fresh) closed order hv
    (Nat.le_refl _) (initial_heapState source closed fresh) run
  exact Nat.le_trans (Nat.mul_le_mul_left frameBytes summary.depth_bound) capacity

end SectorLisp.C

#print axioms SectorLisp.C.mixed_gc_event_range
#print axioms SectorLisp.C.gc_run_ram_bounds
#print axioms SectorLisp.C.gc_run_stack_bytes
