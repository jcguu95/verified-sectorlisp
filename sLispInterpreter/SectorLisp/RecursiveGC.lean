import SectorLisp.CopyRegion
import SectorLisp.Resources

/-! A direct, fuel-bounded signed-word model of recursive C Gc, with car evaluated
before cdr. Reads use the current memory, not a separate immutable source oracle.
The refinement proves scratch writes preserve source words. This is a specified
argument-order model, not a verification of a C compiler or a recursion stack. -/
namespace SectorLisp.C

structure GcResult where
  memory : Memory
  cx : Int
  root : Int

/-- Cons's two predecrement writes, followed by Gc's pointer adjustment. -/
def wordCons (m : Memory) (cx car cdr k : Int) : GcResult :=
  ⟨store (store m (cx - 1) cdr) (cx - 2) car, cx - 2, cx - 2 + k⟩

def wordGc (mark : Nat) (k : Int) : Nat → Memory → Int → Int → Option GcResult
  | 0, _, _, _ => none
  | fuel + 1, m, cx, x =>
    if x < frontier mark then
      match wordGc mark k fuel m cx (m x) with
      | none => none
      | some rp =>
        match wordGc mark k fuel rp.memory rp.cx (rp.memory (x + 1)) with
        | none => none
        | some rq => some (wordCons rq.memory rq.cx rp.root rq.root k)
    else some ⟨m, cx, x⟩

def consWords (m : Memory) (n : Nat) (p q : Int) : Memory :=
  store (store m (cellAddress n + 1) q) (cellAddress n) p

theorem wordCons_frontier (m : Memory) (mark base n : Nat) (p q : Int) :
    wordCons m (frontier n) p q (frontier mark - frontier base) =
      ⟨consWords m n p q, frontier (n + 1),
        cellAddress n + (frontier mark - frontier base)⟩ := by
  have car : frontier n - 2 = cellAddress n := by unfold frontier cellAddress; omega
  have cdr : frontier n - 1 = cellAddress n + 1 := by omega
  have next : cellAddress n = frontier (n + 1) := by
    unfold cellAddress frontier; simp only [Int.natCast_add, Int.natCast_one]
  simp only [wordCons, car, cdr, consWords, next]

theorem consWords_here (m : Memory) (n : Nat) (p q : Int) :
    consWords m n p q (cellAddress n) = p ∧
    consWords m n p q (cellAddress n + 1) = q := by
  have ne : cellAddress n + 1 ≠ cellAddress n := by omega
  simp [consWords, store, ne]

theorem consWords_other (m : Memory) (n : Nat) (p q : Int) (a : Nat) (ne : a ≠ n) :
    consWords m n p q (cellAddress a) = m (cellAddress a) ∧
    consWords m n p q (cellAddress a + 1) = m (cellAddress a + 1) := by
  have h0 : cellAddress a ≠ cellAddress n := by unfold cellAddress; omega
  have h1 : cellAddress a ≠ cellAddress n + 1 := by unfold cellAddress; omega
  have h2 : cellAddress a + 1 ≠ cellAddress n := by unfold cellAddress; omega
  have h3 : cellAddress a + 1 ≠ cellAddress n + 1 := by omega
  simp [consWords, store, h0, h1, h2, h3]

def SourceBound (src : Heap) (base : Nat) : Prop :=
  ∀ a p q, src a = some (p, q) → a < base

/-- Original source words retain unadjusted pointers throughout collection. -/
def SourceLayout (m : Memory) (src : Heap) : Prop :=
  ∀ a p q, src a = some (p, q) →
    m (cellAddress a) = encodePtr p ∧ m (cellAddress a + 1) = encodePtr q

theorem consWords_source {src : Heap} {base n : Nat} (bound : SourceBound src base)
    (hn : base ≤ n) {m : Memory} (source : SourceLayout m src) (p q : Int) :
    SourceLayout (consWords m n p q) src := by
  intro a u v hc
  have ha := bound a u v hc
  have frame := consWords_other m n p q a (by omega)
  exact ⟨frame.1.trans (source a u v hc).1, frame.2.trans (source a u v hc).2⟩

theorem consWords_staged {m : Memory} {h : Heap} {mark base n : Nat}
    (layout : StagedLayout m h mark base (n - base))
    (order : mark ≤ base) (hn : base ≤ n) (p q : Ptr) :
    StagedLayout
      (consWords m n (encodePtr (mapPtr (renumber mark base) p))
        (encodePtr (mapPtr (renumber mark base) q)))
      (write h n (p, q)) mark base (n + 1 - base) := by
  constructor
  · intro a u v ha hc
    have ne : a ≠ n := by omega
    have original : h a = some (u, v) := by simpa [write, ne] using hc
    have frame := consWords_other m n (encodePtr (mapPtr (renumber mark base) p))
      (encodePtr (mapPtr (renumber mark base) q)) a ne
    have fields := layout.1 a u v ha original
    exact ⟨frame.1.trans fields.1, frame.2.trans fields.2⟩
  · intro i u v hi hc
    by_cases eq : base + i = n
    · have fields : (p, q) = (u, v) := by simpa [write, eq] using hc
      cases fields
      rw [eq]
      exact consWords_here _ _ _ _
    · have old : i < n - base := by omega
      have original : h (base + i) = some (u, v) := by simpa [write, eq] using hc
      have frame := consWords_other m n (encodePtr (mapPtr (renumber mark base) p))
        (encodePtr (mapPtr (renumber mark base) q)) (base + i) eq
      have fields := layout.2 i u v old original
      exact ⟨frame.1.trans fields.1, frame.2.trans fields.2⟩

def Realizes (m : Memory) (src : Heap) (mark base : Nat) (r : CopyResult) : Prop :=
  SourceLayout m src ∧ StagedLayout m r.heap mark base (r.next - base)

def physicalResult (mark base : Nat) (m : Memory) (r : CopyResult) : GcResult :=
  ⟨m, frontier r.next, encodePtr (mapPtr (renumber mark base) r.root)⟩

theorem copy_next_mono {src : Heap} {mark fuel h next p r}
    (run : copy src mark fuel h next p = some r) : next ≤ r.next := by
  induction fuel generalizing h next p r with
  | zero => simp [copy] at run
  | succ fuel ih =>
    cases p with
    | atom s => simp only [copy, Option.some.injEq] at run; cases run; exact Nat.le_refl _
    | cell a =>
      by_cases ha : a < mark
      · simp only [copy, if_pos ha, Option.some.injEq] at run
        cases run
        exact Nat.le_refl _
      · cases hc : src a with
        | none => simp [copy, ha, hc] at run
        | some cell =>
          rcases cell with ⟨p, q⟩
          cases hp : copy src mark fuel h next p with
          | none => simp [copy, ha, hc, hp] at run
          | some rp =>
            cases hq : copy src mark fuel rp.heap rp.next q with
            | none => simp [copy, ha, hc, hp, hq] at run
            | some rq =>
              by_cases guard : rq.heap rq.next = none ∧ mark ≤ rq.next
              · simp only [copy, if_neg ha, hc, hp, hq, if_pos guard,
                  Option.some.injEq] at run
                cases run
                have hnp := ih hp
                have hnq := ih hq
                change next ≤ rq.next + 1
                omega
              · simp [copy, ha, hc, hp, hq, guard] at run

/-- Live-memory recursion implements every successful abstract copying run.
In particular, it establishes the preadjusted physical layout from actual writes. -/
theorem wordGc_refines {src : Heap} {mark base fuel h next p r}
    (run : copy src mark fuel h next p = some r)
    (bound : SourceBound src base) (order : mark ≤ base) (hn : base ≤ next)
    {m : Memory} (source : SourceLayout m src)
    (layout : StagedLayout m h mark base (next - base)) :
    ∃ out, wordGc mark (frontier mark - frontier base) fuel m (frontier next)
        (encodePtr p) = some (physicalResult mark base out r) ∧
      Realizes out src mark base r := by
  induction fuel generalizing h next p r m with
  | zero => simp [copy] at run
  | succ fuel ih =>
    cases p with
    | atom s =>
      simp only [copy, Option.some.injEq] at run
      cases run
      refine ⟨m, ?_, source, layout⟩
      have noCopy : ¬ (s : Int) < frontier mark := by unfold frontier; omega
      simp [wordGc, encodePtr, noCopy, physicalResult, mapPtr]
    | cell a =>
      by_cases ha : a < mark
      · simp only [copy, if_pos ha, Option.some.injEq] at run
        cases run
        refine ⟨m, ?_, source, layout⟩
        have noCopy : ¬ cellAddress a < frontier mark := by rw [new_cell_test]; omega
        simp [wordGc, encodePtr, noCopy, physicalResult, mapPtr, renumber_old _ _ _ ha]
      · cases hc : src a with
        | none => simp [copy, ha, hc] at run
        | some cell =>
          rcases cell with ⟨p, q⟩
          cases hp : copy src mark fuel h next p with
          | none => simp [copy, ha, hc, hp] at run
          | some rp =>
            cases hq : copy src mark fuel rp.heap rp.next q with
            | none => simp [copy, ha, hc, hp, hq] at run
            | some rq =>
              by_cases guard : rq.heap rq.next = none ∧ mark ≤ rq.next
              · simp only [copy, if_neg ha, hc, hp, hq, if_pos guard,
                  Option.some.injEq] at run
                cases run
                have hnp := copy_next_mono hp
                obtain ⟨mp, runp, sourcep, layoutp⟩ := ih hp hn source layout
                obtain ⟨mq, runq, sourceq, layoutq⟩ := ih hq (by omega) sourcep layoutp
                let out := consWords mq rq.next
                  (encodePtr (mapPtr (renumber mark base) rp.root))
                  (encodePtr (mapPtr (renumber mark base) rq.root))
                have hnq : base ≤ rq.next := by
                  have monotone := copy_next_mono hq
                  omega
                refine ⟨out, ?_, consWords_source bound hnq sourceq _ _,
                  consWords_staged layoutq order hnq _ _⟩
                have test : cellAddress a < frontier mark := (new_cell_test a mark).2 (by omega)
                have fields := source a p q hc
                have fieldsAfter := sourcep a p q hc
                have adjusted : cellAddress rq.next + (frontier mark - frontier base) =
                    cellAddress (renumber mark base rq.next) := by
                  have idx : rq.next = base + (rq.next - base) := by omega
                  rw [idx, preadjust_pointer, renumber_scratch _ _ _ order]
                simp only [wordGc, show encodePtr (.cell a) = cellAddress a from rfl,
                  if_pos test, fields.1, runp]
                simp only [physicalResult]
                rw [fieldsAfter.2, runq]
                simp only [physicalResult]
                rw [wordCons_frontier]
                simp only [physicalResult, mapPtr, encodePtr, adjusted]
                rfl
              · simp [copy, ha, hc, hp, hq, guard] at run

theorem sourceBound_of_fresh {src : Heap} {base : Nat} (fresh : FreshFrom src base) :
    SourceBound src base := by
  intro a p q hc
  by_cases ha : a < base
  · exact ha
  · have free := fresh a (by omega)
    rw [hc] at free
    cases free

theorem mapPtr_old {mark base : Nat} {p : Ptr} (old : OldPtr mark p) :
    mapPtr (renumber mark base) p = p := by
  cases p with
  | atom s => rfl
  | cell a => simp [mapPtr, renumber_old _ _ _ old]

theorem initial_staged {m : Memory} {src : Heap} {mark base : Nat}
    (source : SourceLayout m src) (closed : OldClosed src mark) :
    StagedLayout m src mark base (base - base) := by
  constructor
  · intro a p q ha hc
    have children := closed a p q ha hc
    rw [mapPtr_old children.1, mapPtr_old children.2]
    exact source a p q hc
  · intro i p q hi
    omega

/-- An initially valid heap and a successful copier run imply correctness of
live-memory recursive collection followed by the actual epilogue move. -/
theorem collector_then_move {m : Memory} {src : Heap} {mark base fuel p v r}
    (source : SourceLayout m src) (bound : SourceBound src base)
    (closed : OldClosed src mark) (order : mark ≤ base)
    (hv : Represents src p v) (run : copy src mark fuel src base p = some r) :
    ∃ out, wordGc mark (frontier mark - frontier base) fuel m (frontier base)
        (encodePtr p) = some (physicalResult mark base out r) ∧
      CRepresents (move (2 * (r.next - base)) out (frontier mark) (frontier base)).memory
        (encodePtr (mapPtr (renumber mark base) r.root)) v := by
  obtain ⟨out, execution, original, staged⟩ := wordGc_refines run bound order
    (Nat.le_refl _) source (initial_staged source closed)
  exact ⟨out, execution, staging_preserves out r.heap mark base (r.next - base)
    order staged (copy_region_represents closed order run hv)⟩

/-- Sufficient depth fuel guarantees the live collector's success and the
post-move tree result. Temporary cells are bounded by unfolded tree size. -/
theorem wordGc_complete_preserves {m : Memory} {src : Heap} {mark base fuel p v}
    (source : SourceLayout m src) (closed : OldClosed src mark) (order : mark ≤ base)
    (fresh : FreshFrom src base) (hv : Represents src p v) (hf : v.depth < fuel) :
    ∃ r out, copy src mark fuel src base p = some r ∧
      wordGc mark (frontier mark - frontier base) fuel m (frontier base)
        (encodePtr p) = some (physicalResult mark base out r) ∧
      base ≤ r.next ∧ r.next ≤ base + v.cells ∧
      CRepresents (move (2 * (r.next - base)) out (frontier mark) (frontier base)).memory
        (encodePtr (mapPtr (renumber mark base) r.root)) v := by
  obtain ⟨r, run, lower, upper, free⟩ := copy_complete hv fresh order hf
  obtain ⟨out, execution, result⟩ := collector_then_move source (sourceBound_of_fresh fresh)
    closed order hv run
  exact ⟨r, out, run, execution, lower, upper, result⟩

end SectorLisp.C

#print axioms SectorLisp.C.wordGc_refines
#print axioms SectorLisp.C.collector_then_move
#print axioms SectorLisp.C.wordGc_complete_preserves
