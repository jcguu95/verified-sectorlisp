import SectorLisp.MixedGC

namespace SectorLisp.C

/-- True chooses cdr first. A path distinguishes nodes in the unfolded tree,
including repeated visits to a shared source cell; the current word state is
also available. Thus a policy can choose independently at every visited node. -/
abbrev OrderPolicy := List Bool → Memory → Int → Int → Bool

def wordGcPolicy (choose : OrderPolicy) (mark : Nat) (k : Int) :
    Nat → List Bool → Memory → Int → Int → Option GcResult
  | 0, _, _, _, _ => none
  | fuel + 1, path, m, cx, x =>
    if x < frontier mark then
      if choose path m cx x then
        match wordGcPolicy choose mark k fuel (true :: path) m cx (m (x + 1)) with
        | none => none
        | some rq =>
          match wordGcPolicy choose mark k fuel (false :: path) rq.memory rq.cx (rq.memory x) with
          | none => none
          | some rp => some (wordCons rp.memory rp.cx rp.root rq.root k)
      else
        match wordGcPolicy choose mark k fuel (false :: path) m cx (m x) with
        | none => none
        | some rp =>
          match wordGcPolicy choose mark k fuel (true :: path) rp.memory rp.cx (rp.memory (x + 1)) with
          | none => none
          | some rq => some (wordCons rq.memory rq.cx rp.root rq.root k)
    else some ⟨m, cx, x⟩

theorem policy_carFirst (mark : Nat) (k : Int) (fuel : Nat) (path : List Bool)
    (m : Memory) (cx x : Int) :
    wordGcPolicy (fun _ _ _ _ => false) mark k fuel path m cx x = wordGc mark k fuel m cx x := by
  induction fuel generalizing path m cx x with
  | zero => rfl
  | succ fuel ih => simp [wordGcPolicy, wordGc, ih] <;> rfl

theorem policy_cdrFirst (mark : Nat) (k : Int) (fuel : Nat) (path : List Bool)
    (m : Memory) (cx x : Int) :
    wordGcPolicy (fun _ _ _ _ => true) mark k fuel path m cx x = wordGcRight mark k fuel m cx x := by
  induction fuel generalizing path m cx x with
  | zero => rfl
  | succ fuel ih => simp [wordGcPolicy, wordGcRight, ih] <;> rfl

/-- Totality and an operational trace for every policy, not a premise that
the policy-selected execution already succeeded. -/
theorem policy_complete_trace (choose : OrderPolicy) {src : Heap} {mark base : Nat}
    (bound : SourceBound src base) (closed : OldClosed src mark) (order : mark ≤ base)
    {p v} (hv : Represents src p v) {fuel : Nat} {path : List Bool} {m : Memory} {h : Heap} {next : Nat}
    (hn : base ≤ next) (state : HeapState src mark base m h next) (hf : v.depth < fuel) :
    ∃ out events peak,
      wordGcPolicy choose mark (frontier mark - frontier base) fuel path m (frontier next)
        (encodePtr p) = some out ∧
      GcRun mark (frontier mark - frontier base) m (frontier next) (encodePtr p) out events peak := by
  induction hv generalizing fuel path m h next with
  | atom s =>
    cases fuel with
    | zero => simp [Value.depth] at hf
    | succ fuel =>
      have stop : frontier mark ≤ encodePtr (.atom s) := by
        change frontier mark ≤ (s : Int)
        unfold frontier
        omega
      refine ⟨⟨m, frontier next, encodePtr (.atom s)⟩, [], 1, ?_, .done _ _ _ stop⟩
      simp [wordGcPolicy, show ¬ encodePtr (.atom s) < frontier mark by omega]
  | @cons a p q x y hc hp hq ihp ihq =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      by_cases ha : a < mark
      · have stop : frontier mark ≤ encodePtr (.cell a) := by
          change frontier mark ≤ cellAddress a
          have test := new_cell_test a mark
          omega
        refine ⟨⟨m, frontier next, encodePtr (.cell a)⟩, [], 1, ?_, .done _ _ _ stop⟩
        simp [wordGcPolicy, show ¬ encodePtr (.cell a) < frontier mark by omega]
      · have test : encodePtr (.cell a) < frontier mark := (new_cell_test a mark).2 (by omega)
        have hfx : x.depth < fuel := by
          have hm := Nat.le_max_left x.depth y.depth
          simp only [Value.depth] at hf
          omega
        have hfy : y.depth < fuel := by
          have hm := Nat.le_max_right x.depth y.depth
          simp only [Value.depth] at hf
          omega
        cases direction : choose path m (frontier next) (encodePtr (.cell a)) with
        | false =>
          obtain ⟨op, ep, dp, execp, tracep⟩ := ihp (path := false :: path) hn state hfx
          obtain ⟨rp, sp⟩ := mixed_gc_refines bound closed order hp hn state tracep
          have hn' : base ≤ rp.next := by have := sp.lower; omega
          obtain ⟨oq, eq, dq, execq, traceq⟩ := ihq (path := true :: path) hn' sp.state hfy
          have car : m (encodePtr (.cell a)) = encodePtr p := (state.source a p q hc).1
          have cdr : op.memory (encodePtr (.cell a) + 1) = encodePtr q := (sp.state.source a p q hc).2
          have first : wordGcPolicy choose mark (frontier mark - frontier base) fuel (false :: path)
              m (frontier next) (m (encodePtr (.cell a))) = some op := by rw [car]; exact execp
          have second : wordGcPolicy choose mark (frontier mark - frontier base) fuel (true :: path)
              op.memory op.cx (op.memory (encodePtr (.cell a) + 1)) = some oq := by
            rw [cdr, summary_cx sp]
            exact execq
          have tp : GcRun mark (frontier mark - frontier base) m (frontier next)
              (m (encodePtr (.cell a))) op ep dp := by rw [car]; exact tracep
          have tq : GcRun mark (frontier mark - frontier base) op.memory op.cx
              (op.memory (encodePtr (.cell a) + 1)) oq eq dq := by
            rw [cdr, summary_cx sp]
            exact traceq
          refine ⟨wordCons oq.memory oq.cx op.root oq.root (frontier mark - frontier base),
            _, _, ?_, .carFirst test tp tq⟩
          simp [wordGcPolicy, test, direction, first, second]
        | true =>
          obtain ⟨oq, eq, dq, execq, traceq⟩ := ihq (path := true :: path) hn state hfy
          obtain ⟨rq, sq⟩ := mixed_gc_refines bound closed order hq hn state traceq
          have hn' : base ≤ rq.next := by have := sq.lower; omega
          obtain ⟨op, ep, dp, execp, tracep⟩ := ihp (path := false :: path) hn' sq.state hfx
          have cdr : m (encodePtr (.cell a) + 1) = encodePtr q := (state.source a p q hc).2
          have car : oq.memory (encodePtr (.cell a)) = encodePtr p := (sq.state.source a p q hc).1
          have first : wordGcPolicy choose mark (frontier mark - frontier base) fuel (true :: path)
              m (frontier next) (m (encodePtr (.cell a) + 1)) = some oq := by rw [cdr]; exact execq
          have second : wordGcPolicy choose mark (frontier mark - frontier base) fuel (false :: path)
              oq.memory oq.cx (oq.memory (encodePtr (.cell a))) = some op := by
            rw [car, summary_cx sq]
            exact execp
          have tq : GcRun mark (frontier mark - frontier base) m (frontier next)
              (m (encodePtr (.cell a) + 1)) oq eq dq := by rw [cdr]; exact traceq
          have tp : GcRun mark (frontier mark - frontier base) oq.memory oq.cx
              (oq.memory (encodePtr (.cell a))) op ep dp := by
            rw [car, summary_cx sq]
            exact tracep
          refine ⟨wordCons op.memory op.cx op.root oq.root (frontier mark - frontier base),
            _, _, ?_, .cdrFirst test tq tp⟩
          simp [wordGcPolicy, test, direction, first, second]

/-- From the original physical source, every policy returns successfully and
its overlapping epilogue preserves the input tree, with size/depth bounds. -/
theorem policy_gc_total_preserves (choose : OrderPolicy) {src : Heap} {mark base fuel : Nat}
    {m : Memory} {p v} (source : SourceLayout m src) (closed : OldClosed src mark)
    (order : mark ≤ base) (fresh : FreshFrom src base) (hv : Represents src p v)
    (hf : v.depth < fuel) :
    ∃ out events peak next,
      wordGcPolicy choose mark (frontier mark - frontier base) fuel [] m (frontier base)
        (encodePtr p) = some out ∧
      GcRun mark (frontier mark - frontier base) m (frontier base) (encodePtr p) out events peak ∧
      out.cx = frontier next ∧ base ≤ next ∧ next ≤ base + v.cells ∧ peak ≤ v.depth + 1 ∧
      CRepresents (move (2 * (next - base)) out.memory (frontier mark) (frontier base)).memory
        out.root v := by
  obtain ⟨out, events, peak, execution, trace⟩ := policy_complete_trace choose
    (sourceBound_of_fresh fresh) closed order hv (Nat.le_refl _) (initial_heapState source closed fresh) hf
  obtain ⟨next, cx, lower, upper, height, tree⟩ := mixed_gc_then_move source closed order fresh hv trace
  exact ⟨out, events, peak, next, execution, trace, cx, lower, upper, height, tree⟩

end SectorLisp.C

#print axioms SectorLisp.C.policy_carFirst
#print axioms SectorLisp.C.policy_cdrFirst
#print axioms SectorLisp.C.policy_complete_trace
#print axioms SectorLisp.C.policy_gc_total_preserves
