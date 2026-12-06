import SectorLisp.GcInt32

namespace SectorLisp.C

/-- Current scalar inputs require a frontier bound, not a bound on the entire
unfolded tree that may contain many old cells and shared references. -/
theorem input32_actual {src : Heap} {mark base next : Nat} {p v}
    (bound : SourceBound src base) (order : mark ≤ base) (hn : base ≤ next)
    (capacity : next ≤ 8192) (tree : Represents src p v) (atoms : AtomsFit32 v) :
    Input32 mark (frontier mark - frontier base) (frontier next) (encodePtr p) :=
  ⟨frontier_int32 (by omega), gc_offset_int32 order (by omega), frontier_int32 capacity,
    source_ptr_int32 bound (by omega) tree atoms⟩

theorem gc_run_input_capacity {src : Heap} {mark base next : Nat} {p v m h out events peak}
    (bound : SourceBound src base) (closed : OldClosed src mark) (order : mark ≤ base)
    (tree : Represents src p v) (hn : base ≤ next) (state : HeapState src mark base m h next)
    (run : GcRun mark (frontier mark - frontier base) m (frontier next) (encodePtr p) out events peak)
    (capacity : -16384 ≤ out.cx) : next ≤ 8192 := by
  obtain ⟨r, summary⟩ := mixed_gc_refines bound closed order tree hn state run
  have counter := summary_cx summary
  have lower := summary.lower
  rw [counter] at capacity
  unfold frontier at capacity
  omega

/-- A completed execution's actual scratch bound suffices for every recursive
integer operand. This is partial correctness with an execution allocation
certificate, independent of the conservative unfolded-tree totality budget. -/
theorem checked_gc_actual {src : Heap} {mark base : Nat}
    (bound : SourceBound src base) (closed : OldClosed src mark) (order : mark ≤ base)
    {p v} (tree : Represents src p v) {m : Memory} {h : Heap} {next : Nat}
    (hn : base ≤ next) (state : HeapState src mark base m h next) (atoms : AtomsFit32 v)
    {out events peak}
    (run : GcRun mark (frontier mark - frontier base) m (frontier next) (encodePtr p) out events peak)
    (capacity : -16384 ≤ out.cx) :
    CheckedGcRun mark (frontier mark - frontier base) m (frontier next) (encodePtr p) out events peak := by
  induction tree generalizing m h next out events peak with
  | atom s =>
    have current := gc_run_input_capacity bound closed order (.atom s) hn state run capacity
    have input := input32_actual bound order hn current (.atom s) atoms
    have stop : frontier mark ≤ encodePtr (.atom s) := by
      change frontier mark ≤ (s : Int)
      unfold frontier
      omega
    obtain ⟨rfl, rfl, rfl⟩ := gcRun_stops run stop
    exact .done _ _ _ stop input
  | @cons a p q x y hc hp hq ihp ihq =>
    have current := gc_run_input_capacity bound closed order (.cons hc hp hq) hn state run capacity
    have input := input32_actual bound order hn current (.cons hc hp hq) atoms
    change AtomsFit32 x ∧ AtomsFit32 y at atoms
    have cellCap : a < 8192 := by have := bound a p q hc; omega
    have add : Int32Safe (encodePtr (.cell a) + 1) := cdrAddress_int32 cellCap
    by_cases ha : a < mark
    · have stop : frontier mark ≤ encodePtr (.cell a) := by
        change frontier mark ≤ cellAddress a
        have := new_cell_test a mark
        omega
      obtain ⟨rfl, rfl, rfl⟩ := gcRun_stops run stop
      exact .done _ _ _ stop input
    · have test : encodePtr (.cell a) < frontier mark := (new_cell_test a mark).2 (by omega)
      rcases gcRun_copies run test with left | right
      · obtain ⟨op, oq, ep, eq, dp, dq, runp, runq, output, trace, height⟩ := left
        have car : m (encodePtr (.cell a)) = encodePtr p := (state.source a p q hc).1
        rw [car] at runp
        obtain ⟨rp, sp⟩ := mixed_gc_refines bound closed order hp hn state runp
        have hnp : base ≤ rp.next := by have := sp.lower; omega
        have cdr : op.memory (encodePtr (.cell a) + 1) = encodePtr q := (sp.state.source a p q hc).2
        rw [cdr, summary_cx sp] at runq
        obtain ⟨rq, sq⟩ := mixed_gc_refines bound closed order hq hnp sp.state runq
        have capq : -16384 ≤ oq.cx := by rw [output] at capacity; change -16384 ≤ oq.cx - 2 at capacity; omega
        have capp : -16384 ≤ op.cx := by
          rw [summary_cx sp, summary_cx sq] at *
          have lower := sq.lower
          unfold frontier at *
          omega
        have checkp := ihp hn state atoms.1 runp capp
        have checkq := ihq hnp sp.state atoms.2 runq capq
        have rawp : CheckedGcRun mark (frontier mark - frontier base) m (frontier next)
            (m (encodePtr (.cell a))) op ep dp := by rw [car]; exact checkp
        have rawq : CheckedGcRun mark (frontier mark - frontier base) op.memory op.cx
            (op.memory (encodePtr (.cell a) + 1)) oq eq dq := by
          rw [cdr, summary_cx sp]
          exact checkq
        have cons : Cons32 oq.cx op.root oq.root (frontier mark - frontier base) := by
          rw [summary_cx sq]
          apply cons32_from_capacity order (by have := sq.lower; omega)
            ?_ (checked_gc_output checkp).2 (checked_gc_output checkq).2
          rw [output, summary_cx sq] at capacity
          change -16384 ≤ frontier rq.next - 2 at capacity
          unfold frontier at capacity
          omega
        rw [output, trace, height]
        exact .carFirst test input add rawp rawq cons
      · obtain ⟨op, oq, ep, eq, dp, dq, runq, runp, output, trace, height⟩ := right
        have cdr : m (encodePtr (.cell a) + 1) = encodePtr q := (state.source a p q hc).2
        rw [cdr] at runq
        obtain ⟨rq, sq⟩ := mixed_gc_refines bound closed order hq hn state runq
        have hnq : base ≤ rq.next := by have := sq.lower; omega
        have car : oq.memory (encodePtr (.cell a)) = encodePtr p := (sq.state.source a p q hc).1
        rw [car, summary_cx sq] at runp
        obtain ⟨rp, sp⟩ := mixed_gc_refines bound closed order hp hnq sq.state runp
        have capp : -16384 ≤ op.cx := by rw [output] at capacity; change -16384 ≤ op.cx - 2 at capacity; omega
        have capq : -16384 ≤ oq.cx := by
          rw [summary_cx sq, summary_cx sp] at *
          have lower := sp.lower
          unfold frontier at *
          omega
        have checkq := ihq hn state atoms.2 runq capq
        have checkp := ihp hnq sq.state atoms.1 runp capp
        have rawq : CheckedGcRun mark (frontier mark - frontier base) m (frontier next)
            (m (encodePtr (.cell a) + 1)) oq eq dq := by rw [cdr]; exact checkq
        have rawp : CheckedGcRun mark (frontier mark - frontier base) oq.memory oq.cx
            (oq.memory (encodePtr (.cell a))) op ep dp := by
          rw [car, summary_cx sq]
          exact checkp
        have cons : Cons32 op.cx op.root oq.root (frontier mark - frontier base) := by
          rw [summary_cx sp]
          apply cons32_from_capacity order (by have := sp.lower; omega)
            ?_ (checked_gc_output checkp).2 (checked_gc_output checkq).2
          rw [output, summary_cx sp] at capacity
          change -16384 ≤ frontier rp.next - 2 at capacity
          unfold frontier at capacity
          omega
        rw [output, trace, height]
        exact .cdrFirst test input add rawq rawp cons

theorem gc_int32_actual {src : Heap} {mark base : Nat} {m : Memory} {p v out events peak}
    (source : SourceLayout m src) (closed : OldClosed src mark) (order : mark ≤ base)
    (fresh : FreshFrom src base) (tree : Represents src p v) (atoms : AtomsFit32 v)
    (run : GcRun mark (frontier mark - frontier base) m (frontier base) (encodePtr p) out events peak)
    (capacity : -16384 ≤ out.cx) :
    CheckedGcRun mark (frontier mark - frontier base) m (frontier base) (encodePtr p) out events peak :=
  checked_gc_actual (sourceBound_of_fresh fresh) closed order tree (Nat.le_refl _)
    (initial_heapState source closed fresh) atoms run capacity

theorem gc_ram_actual {src : Heap} {mark base : Nat} {m : Memory} {p v out events peak}
    (source : SourceLayout m src) (closed : OldClosed src mark) (order : mark ≤ base)
    (fresh : FreshFrom src base) (tree : Represents src p v)
    (run : GcRun mark (frontier mark - frontier base) m (frontier base) (encodePtr p) out events peak)
    (capacity : -16384 ≤ out.cx) :
    out.cx ≤ 0 ∧ ∀ event, event ∈ events → -16384 ≤ event.address ∧ event.address < 16384 := by
  obtain ⟨r, summary⟩ := mixed_gc_refines (sourceBound_of_fresh fresh) closed order tree
    (Nat.le_refl _) (initial_heapState source closed fresh) run
  have range := mixed_gc_event_range (sourceBound_of_fresh fresh) closed order tree
    (Nat.le_refl _) (initial_heapState source closed fresh) run
  refine ⟨?_, ?_⟩
  · rw [summary_cx summary]; unfold frontier; omega
  · intro event member
    have bounds := range event member
    exact ⟨by omega, by omega⟩

end SectorLisp.C

#print axioms SectorLisp.C.input32_actual
#print axioms SectorLisp.C.gc_run_input_capacity
#print axioms SectorLisp.C.checked_gc_actual
#print axioms SectorLisp.C.gc_int32_actual
#print axioms SectorLisp.C.gc_ram_actual
