import SectorLisp.GcBounds

namespace SectorLisp.C

def AtomsFit32 : Value → Prop
  | .atom s => s ≤ 2147483647
  | .cons x y => AtomsFit32 x ∧ AtomsFit32 y

theorem frontier_int32 {n : Nat} (capacity : n ≤ 8192) : Int32Safe (frontier n) := by
  unfold Int32Safe frontier
  constructor <;> omega

theorem cellAddress_int32 {a : Nat} (capacity : a < 8192) : Int32Safe (cellAddress a) := by
  unfold Int32Safe cellAddress
  constructor <;> omega

theorem cdrAddress_int32 {a : Nat} (capacity : a < 8192) : Int32Safe (cellAddress a + 1) := by
  unfold Int32Safe cellAddress
  constructor <;> omega

theorem gc_offset_int32 {mark base : Nat} (order : mark ≤ base) (capacity : base ≤ 8192) :
    Int32Safe (frontier mark - frontier base) := by
  unfold Int32Safe frontier
  constructor <;> omega

theorem source_ptr_int32 {src : Heap} {base : Nat} (bound : SourceBound src base)
    (capacity : base ≤ 8192) {p v} (hv : Represents src p v) (atoms : AtomsFit32 v) :
    Int32Safe (encodePtr p) := by
  cases hv with
  | atom s =>
    change s ≤ 2147483647 at atoms
    change Int32Safe (s : Int)
    unfold Int32Safe
    constructor <;> omega
  | @cons a p q x y hc hp hq =>
    have ha := bound a p q hc
    exact cellAddress_int32 (by omega)

theorem renumber_lt_next {mark base next a : Nat} (order : mark ≤ base)
    (hn : base ≤ next) (allowed : Allowed mark base next (.cell a)) :
    renumber mark base a < next := by
  unfold renumber
  by_cases ha : a < mark
  · simp only [if_pos ha]
    omega
  · simp only [if_neg ha]
    simp only [Allowed] at allowed
    omega

theorem mapped_ptr_int32 {h : Heap} {mark base next : Nat} (order : mark ≤ base)
    (hn : base ≤ next) (capacity : next ≤ 8192) {p v} (hv : Represents h p v)
    (allowed : Allowed mark base next p) (atoms : AtomsFit32 v) :
    Int32Safe (encodePtr (mapPtr (renumber mark base) p)) := by
  cases hv with
  | atom s =>
    change s ≤ 2147483647 at atoms
    change Int32Safe (s : Int)
    unfold Int32Safe
    constructor <;> omega
  | @cons a p q x y hc hp hq =>
    have ha := renumber_lt_next order hn allowed
    exact cellAddress_int32 (by omega)

/-- Scalars used by the comparison and each call's inputs. -/
structure Input32 (mark : Nat) (k cx x : Int) : Prop where
  threshold : Int32Safe (frontier mark)
  offset : Int32Safe k
  counter : Int32Safe cx
  pointer : Int32Safe x

/-- All Cons operands and intermediate arithmetic results, including both
predecrements and Gc's final `cx + k` pointer adjustment. -/
structure Cons32 (cx car cdr k : Int) : Prop where
  counter : Int32Safe cx
  car : Int32Safe car
  cdr : Int32Safe cdr
  offset : Int32Safe k
  cdrAddress : Int32Safe (cx - 1)
  carAddress : Int32Safe (cx - 2)
  adjusted : Int32Safe (cx - 2 + k)

theorem input32_from_source {src : Heap} {mark base next : Nat} {p v}
    (bound : SourceBound src base) (order : mark ≤ base) (hn : base ≤ next)
    (capacity : next + v.cells ≤ 8192) (hv : Represents src p v) (atoms : AtomsFit32 v) :
    Input32 mark (frontier mark - frontier base) (frontier next) (encodePtr p) :=
  ⟨frontier_int32 (by omega), gc_offset_int32 order (by omega), frontier_int32 (by omega),
    source_ptr_int32 bound (by omega) hv atoms⟩

theorem cons32_from_capacity {mark base n : Nat} (order : mark ≤ base) (hn : base ≤ n)
    (capacity : n + 1 ≤ 8192) {p q : Int} (hp : Int32Safe p) (hq : Int32Safe q) :
    Cons32 (frontier n) p q (frontier mark - frontier base) := by
  refine ⟨frontier_int32 (by omega), hp, hq, gc_offset_int32 order (by omega), ?_, ?_, ?_⟩
  all_goals unfold Int32Safe frontier; constructor <;> omega

theorem summary_int32 {src mark base h next v out peak r}
    (s : RunSummary src mark base h next v out peak r) (order : mark ≤ base)
    (hn : base ≤ next) (capacity : next + v.cells ≤ 8192) (atoms : AtomsFit32 v) :
    Int32Safe out.cx ∧ Int32Safe out.root := by
  have cap : r.next ≤ 8192 := by have := s.upper; omega
  have lower : base ≤ r.next := by have := s.lower; omega
  rw [summary_cx s, summary_root s]
  exact ⟨frontier_int32 cap, mapped_ptr_int32 order lower cap s.tree s.allowed atoms⟩

/-- A recursive arithmetic certificate for the exact operational execution.
It has the same guards, calls, stores, events and peak as GcRun, with proofs
that every frame input and every Cons intermediate fits signed 32-bit int. -/
inductive CheckedGcRun (mark : Nat) (k : Int) :
    Memory → Int → Int → GcResult → List Access → Nat → Prop where
  | done (m cx x) : frontier mark ≤ x → Input32 mark k cx x →
      CheckedGcRun mark k m cx x ⟨m, cx, x⟩ [] 1
  | carFirst {m cx x rp rq ep eq dp dq} : x < frontier mark → Input32 mark k cx x →
      Int32Safe (x + 1) → CheckedGcRun mark k m cx (m x) rp ep dp →
      CheckedGcRun mark k rp.memory rp.cx (rp.memory (x + 1)) rq eq dq →
      Cons32 rq.cx rp.root rq.root k →
      CheckedGcRun mark k m cx x (wordCons rq.memory rq.cx rp.root rq.root k)
        ((.read x (m x) :: ep) ++ (.read (x + 1) (rp.memory (x + 1)) :: eq) ++
          consAccess rq.cx rp.root rq.root) (max dp dq + 1)
  | cdrFirst {m cx x rp rq ep eq dp dq} : x < frontier mark → Input32 mark k cx x →
      Int32Safe (x + 1) → CheckedGcRun mark k m cx (m (x + 1)) rq eq dq →
      CheckedGcRun mark k rq.memory rq.cx (rq.memory x) rp ep dp →
      Cons32 rp.cx rp.root rq.root k →
      CheckedGcRun mark k m cx x (wordCons rp.memory rp.cx rp.root rq.root k)
        ((.read (x + 1) (m (x + 1)) :: eq) ++ (.read x (rq.memory x) :: ep) ++
          consAccess rp.cx rp.root rq.root) (max dq dp + 1)

theorem checked_gc_erases {mark k m cx x out events peak}
    (checked : CheckedGcRun mark k m cx x out events peak) : GcRun mark k m cx x out events peak := by
  induction checked with
  | done m cx x stop input => exact .done m cx x stop
  | carFirst test input add hp hq cons ihp ihq => exact .carFirst test ihp ihq
  | cdrFirst test input add hq hp cons ihq ihp => exact .cdrFirst test ihq ihp

theorem checked_gc_input {mark k m cx x out events peak}
    (checked : CheckedGcRun mark k m cx x out events peak) : Input32 mark k cx x := by
  cases checked with
  | done m cx x stop input => exact input
  | carFirst test input => exact input
  | cdrFirst test input => exact input

theorem checked_gc_output {mark k m cx x out events peak}
    (checked : CheckedGcRun mark k m cx x out events peak) : Int32Safe out.cx ∧ Int32Safe out.root := by
  cases checked with
  | done m cx x stop input => exact ⟨input.counter, input.pointer⟩
  | carFirst test input add hp hq cons => exact ⟨cons.carAddress, cons.adjusted⟩
  | cdrFirst test input add hq hp cons => exact ⟨cons.carAddress, cons.adjusted⟩

def Access.value : Access → Int
  | .read _ v => v
  | .write _ v => v

def Events32 (events : List Access) : Prop :=
  ∀ event, event ∈ events → Int32Safe event.address ∧ Int32Safe event.value

theorem events32_nil : Events32 [] := by intro event he; cases he

theorem events32_cons {event : Access} {events : List Access}
    (head : Int32Safe event.address ∧ Int32Safe event.value) (tail : Events32 events) :
    Events32 (event :: events) := by
  intro e he
  rcases List.mem_cons.mp he with rfl | ht
  · exact head
  · exact tail e ht

theorem events32_append {xs ys : List Access} (hx : Events32 xs) (hy : Events32 ys) :
    Events32 (xs ++ ys) := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · exact hx e h
  · exact hy e h

theorem consAccess_int32 {cx p q k} (cons : Cons32 cx p q k) : Events32 (consAccess cx p q) :=
  events32_cons (event := .write (cx - 1) q) ⟨cons.cdrAddress, cons.cdr⟩
    (events32_cons (event := .write (cx - 2) p) ⟨cons.carAddress, cons.car⟩ events32_nil)

theorem checked_gc_events {mark k m cx x out events peak}
    (checked : CheckedGcRun mark k m cx x out events peak) : Events32 events := by
  induction checked with
  | done => exact events32_nil
  | @carFirst m cx x rp rq ep eq dp dq test input add hp hq cons ihp ihq =>
    simpa only [List.append_assoc] using
      events32_append
        (events32_cons (event := .read x (m x)) ⟨input.pointer, (checked_gc_input hp).pointer⟩ ihp)
        (events32_append
          (events32_cons (event := .read (x + 1) (rp.memory (x + 1)))
            ⟨add, (checked_gc_input hq).pointer⟩ ihq) (consAccess_int32 cons))
  | @cdrFirst m cx x rp rq ep eq dp dq test input add hq hp cons ihq ihp =>
    simpa only [List.append_assoc] using
      events32_append
        (events32_cons (event := .read (x + 1) (m (x + 1))) ⟨add, (checked_gc_input hq).pointer⟩ ihq)
        (events32_append
          (events32_cons (event := .read x (rq.memory x))
            ⟨input.pointer, (checked_gc_input hp).pointer⟩ ihp) (consAccess_int32 cons))

/-- The certificate follows from the exact execution and explicit source,
capacity and atom bounds; it is not an additional success premise. -/
theorem checked_gc_refines {src : Heap} {mark base : Nat}
    (bound : SourceBound src base) (closed : OldClosed src mark) (order : mark ≤ base)
    {p v} (hv : Represents src p v) {m : Memory} {h : Heap} {next : Nat}
    (hn : base ≤ next) (state : HeapState src mark base m h next)
    (capacity : next + v.cells ≤ 8192) (atoms : AtomsFit32 v)
    {out events peak}
    (run : GcRun mark (frontier mark - frontier base) m (frontier next) (encodePtr p)
      out events peak) :
    CheckedGcRun mark (frontier mark - frontier base) m (frontier next) (encodePtr p)
      out events peak := by
  induction hv generalizing m h next out events peak with
  | atom s =>
    have input := input32_from_source bound order hn capacity (.atom s) atoms
    have stop : frontier mark ≤ encodePtr (.atom s) := by
      change frontier mark ≤ (s : Int)
      unfold frontier
      omega
    obtain ⟨rfl, rfl, rfl⟩ := gcRun_stops run stop
    exact .done _ _ _ stop input
  | @cons a p q x y hc hp hq ihp ihq =>
    have input := input32_from_source bound order hn capacity (.cons hc hp hq) atoms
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
      simp only [Value.cells] at capacity
      rcases gcRun_copies run test with left | right
      · obtain ⟨op, oq, ep, eq, dp, dq, runp, runq, output, trace, height⟩ := left
        have car : m (encodePtr (.cell a)) = encodePtr p := (state.source a p q hc).1
        rw [car] at runp
        have capp : next + x.cells ≤ 8192 := by omega
        have checkp := ihp hn state capp atoms.1 runp
        obtain ⟨rp, sp⟩ := mixed_gc_refines bound closed order hp hn state runp
        have hnp : base ≤ rp.next := by have := sp.lower; omega
        have capq : rp.next + y.cells ≤ 8192 := by have := sp.upper; omega
        have cdr : op.memory (encodePtr (.cell a) + 1) = encodePtr q := (sp.state.source a p q hc).2
        rw [cdr, summary_cx sp] at runq
        have checkq := ihq hnp sp.state capq atoms.2 runq
        obtain ⟨rq, sq⟩ := mixed_gc_refines bound closed order hq hnp sp.state runq
        have rawp : CheckedGcRun mark (frontier mark - frontier base) m (frontier next)
            (m (encodePtr (.cell a))) op ep dp := by rw [car]; exact checkp
        have rawq : CheckedGcRun mark (frontier mark - frontier base) op.memory op.cx
            (op.memory (encodePtr (.cell a) + 1)) oq eq dq := by
          rw [cdr, summary_cx sp]
          exact checkq
        have safeP := (summary_int32 sp order hn capp atoms.1).2
        have safeQ := (summary_int32 sq order hnp capq atoms.2).2
        have cons : Cons32 oq.cx op.root oq.root (frontier mark - frontier base) := by
          rw [summary_cx sq]
          apply cons32_from_capacity order (by have := sq.lower; omega)
            (by have := sp.upper; have := sq.upper; omega) safeP safeQ
        rw [output, trace, height]
        exact .carFirst test input add rawp rawq cons
      · obtain ⟨op, oq, ep, eq, dp, dq, runq, runp, output, trace, height⟩ := right
        have cdr : m (encodePtr (.cell a) + 1) = encodePtr q := (state.source a p q hc).2
        rw [cdr] at runq
        have capq : next + y.cells ≤ 8192 := by omega
        have checkq := ihq hn state capq atoms.2 runq
        obtain ⟨rq, sq⟩ := mixed_gc_refines bound closed order hq hn state runq
        have hnq : base ≤ rq.next := by have := sq.lower; omega
        have capp : rq.next + x.cells ≤ 8192 := by have := sq.upper; omega
        have car : oq.memory (encodePtr (.cell a)) = encodePtr p := (sq.state.source a p q hc).1
        rw [car, summary_cx sq] at runp
        have checkp := ihp hnq sq.state capp atoms.1 runp
        obtain ⟨rp, sp⟩ := mixed_gc_refines bound closed order hp hnq sq.state runp
        have rawq : CheckedGcRun mark (frontier mark - frontier base) m (frontier next)
            (m (encodePtr (.cell a) + 1)) oq eq dq := by rw [cdr]; exact checkq
        have rawp : CheckedGcRun mark (frontier mark - frontier base) oq.memory oq.cx
            (oq.memory (encodePtr (.cell a))) op ep dp := by
          rw [car, summary_cx sq]
          exact checkp
        have safeQ := (summary_int32 sq order hn capq atoms.2).2
        have safeP := (summary_int32 sp order hnq capp atoms.1).2
        have cons : Cons32 op.cx op.root oq.root (frontier mark - frontier base) := by
          rw [summary_cx sp]
          apply cons32_from_capacity order (by have := sp.lower; omega)
            (by have := sq.upper; have := sp.upper; omega) safeP safeQ
        rw [output, trace, height]
        exact .cdrFirst test input add rawq rawp cons

theorem gc_int32_checked {src : Heap} {mark base : Nat} {m : Memory} {p v out events peak}
    (source : SourceLayout m src) (closed : OldClosed src mark) (order : mark ≤ base)
    (fresh : FreshFrom src base) (hv : Represents src p v)
    (capacity : base + v.cells ≤ 8192) (atoms : AtomsFit32 v)
    (run : GcRun mark (frontier mark - frontier base) m (frontier base) (encodePtr p)
      out events peak) :
    CheckedGcRun mark (frontier mark - frontier base) m (frontier base) (encodePtr p)
      out events peak :=
  checked_gc_refines (sourceBound_of_fresh fresh) closed order hv (Nat.le_refl _)
    (initial_heapState source closed fresh) capacity atoms run

end SectorLisp.C

#print axioms SectorLisp.C.checked_gc_erases
#print axioms SectorLisp.C.checked_gc_events
#print axioms SectorLisp.C.checked_gc_output
#print axioms SectorLisp.C.checked_gc_refines
#print axioms SectorLisp.C.gc_int32_checked
