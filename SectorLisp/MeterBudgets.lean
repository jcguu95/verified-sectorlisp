import SectorLisp.WordAccessBounds

namespace SectorLisp.Word.Metered
open C

/-- Remaining capacity is passed through sequential calls using their proved
allocation history, without assuming per-step heap or memory safety. -/
def Budget (h : Lisp.State) (meter : Meter) : Prop := h.next + meter.allocations ≤ 8192

theorem budget_current {h : Lisp.State} {meter : Meter} (budget : Budget h meter) : h.next ≤ 8192 := by
  unfold Budget at budget
  omega

theorem budget_enter {h : Lisp.State} {meter : Meter} (budget : Budget h (enter meter)) :
    Budget h meter := budget

theorem budget_seq_left {h : Lisp.State} {a b : Meter} (budget : Budget h (seq a b)) : Budget h a := by
  change h.next + (a.allocations + b.allocations) ≤ 8192 at budget
  unfold Budget
  omega

theorem prefix_frontier_bound {st st1 : State} {h h1 : Lisp.State} {meter : Meter}
    (matched : Matches st h) (matched1 : Matches st1 h1) (within : Within st.cx meter st1.cx) :
    h1.next ≤ h.next + meter.allocations := by
  have lower := within.1
  rw [matched.1, matched1.1] at lower
  unfold frontier at lower
  omega

theorem budget_seq_right {st st1 : State} {h h1 : Lisp.State} {a b : Meter}
    (matched : Matches st h) (matched1 : Matches st1 h1) (within : Within st.cx a st1.cx)
    (budget : Budget h (seq a b)) : Budget h1 b := by
  have priorFrontier :=  prefix_frontier_bound matched matched1 within
  change h.next + (a.allocations + b.allocations) ≤ 8192 at budget
  unfold Budget
  omega

theorem budget_cons {h : Lisp.State} {cx : Int} (budget : Budget h (consMeter cx)) :
    h.next + 1 ≤ 8192 := budget

/-- Every recorded counter has a signed integer bound under the input budget. -/
theorem run_counters_int32 {cfg st call st' result events meter}
    (run : Run cfg st call st' result events meter) {h : Lisp.State}
    (matched : Matches st h) (valid : Lisp.Valid h) (live : LiveCall h call)
    (budget : Budget h meter) :
    Int32Safe st'.cx ∧ ∀ cx, cx ∈ meter.counters → Int32Safe cx := by
  have bounds := run_frontiers_ram run matched valid live budget
  refine ⟨?_, ?_⟩
  · unfold Int32Safe
    constructor <;> omega
  · intro cx member
    have bounded := bounds.2.2 cx member
    unfold Int32Safe
    constructor <;> omega

end SectorLisp.Word.Metered

#print axioms SectorLisp.Word.Metered.budget_current
#print axioms SectorLisp.Word.Metered.prefix_frontier_bound
#print axioms SectorLisp.Word.Metered.budget_seq_right
#print axioms SectorLisp.Word.Metered.run_counters_int32

namespace SectorLisp.C

/-- Every loop counter A/B and the fixed C threshold fit signed int throughout
all predecrements. The actual counted MoveRun is already tied to the C guard. -/
theorem move_controls32 {n : Nat} {a b : Int} (order : b ≤ a)
    (lower : -16384 ≤ b - n) (upper : a ≤ 16384) :
    Int32Safe (b - n) ∧ ∀ i : Nat, i ≤ n → Int32Safe (a - i) ∧ Int32Safe (b - i) := by
  refine ⟨?_, ?_⟩
  · unfold Int32Safe
    constructor <;> omega
  · intro i hi
    unfold Int32Safe
    constructor <;> constructor <;> omega

end SectorLisp.C

#print axioms SectorLisp.C.move_controls32
