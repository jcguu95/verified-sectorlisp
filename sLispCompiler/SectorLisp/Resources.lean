import SectorLisp.Copy

namespace SectorLisp

def Value.depth : Value → Nat
  | .atom _ => 0
  | .cons x y => max x.depth y.depth + 1

def Value.cells : Value → Nat
  | .atom _ => 0
  | .cons x y => x.cells + y.cells + 1

/-- All addresses at or above the allocation frontier are free. -/
def FreshFrom (h : Heap) (next : Nat) : Prop :=
  ∀ a, next ≤ a → h a = none

theorem freshFrom_write {h : Heap} {next : Nat} (fresh : FreshFrom h next) (c : Cell) :
    FreshFrom (write h next c) (next + 1) := by
  intro a ha
  have ne : a ≠ next := by omega
  simp [write, ne, fresh a (by omega)]

/-- Sufficient fuel and an unbounded fresh destination guarantee successful
copying. Allocations are bounded by unfolded tree size, not source DAG size.
This theorem does not yet bound finite RAM, physical staging or the machine stack. -/
theorem copy_complete {src : Heap} {p v} (hv : Represents src p v)
    {mark h next fuel} (fresh : FreshFrom h next) (hn : mark ≤ next)
    (hf : v.depth < fuel) :
    ∃ r, copy src mark fuel h next p = some r ∧
      next ≤ r.next ∧ r.next ≤ next + v.cells ∧ FreshFrom r.heap r.next := by
  induction hv generalizing h next fuel with
  | atom s =>
    cases fuel with
    | zero => simp [Value.depth] at hf
    | succ fuel => exact ⟨⟨h, next, .atom s⟩, rfl, Nat.le_refl _, by simp [Value.cells], fresh⟩
  | @cons a p q x y hc hp hq ihp ihq =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      by_cases ha : a < mark
      · refine ⟨⟨h, next, .cell a⟩, ?_, Nat.le_refl _, ?_, fresh⟩
        · simp [copy, ha]
        · change next ≤ next + (Value.cons x y).cells
          omega
      · have hfx : x.depth < fuel := by
          have hm := Nat.le_max_left x.depth y.depth
          simp only [Value.depth] at hf
          omega
        have hfy : y.depth < fuel := by
          have hm := Nat.le_max_right x.depth y.depth
          simp only [Value.depth] at hf
          omega
        obtain ⟨rp, runp, hnp, hbp, freshp⟩ := ihp fresh hn hfx
        obtain ⟨rq, runq, hnq, hbq, freshq⟩ := ihq freshp (by omega) hfy
        have guard : rq.heap rq.next = none ∧ mark ≤ rq.next :=
          ⟨freshq _ (Nat.le_refl _), by omega⟩
        refine ⟨⟨write rq.heap rq.next (rp.root, rq.root), rq.next + 1, .cell rq.next⟩,
          ?_, ?_, ?_, freshFrom_write freshq _⟩
        · simp [copy, ha, hc, runp, runq, guard]
        · change next ≤ rq.next + 1
          omega
        · change rq.next + 1 ≤ next + (Value.cons x y).cells
          simp only [Value.cells]
          omega

end SectorLisp

#print axioms SectorLisp.copy_complete
