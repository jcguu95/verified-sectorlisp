import SectorLisp.WordAtoms

namespace SectorLisp.Word.Metered
open C

/-- Cumulative allocation charges never credit a collection for reclaimed cells.
Counters record every procedure boundary, Cons frontier and GC scratch frontier.
Frames count abstract procedure nesting; ABI/I/O lowering is separate. -/
structure Meter where
  allocations : Nat
  counters : List Int
  frames : Nat

def seq (a b : Meter) : Meter :=
  ⟨a.allocations + b.allocations, a.counters ++ b.counters, max a.frames b.frames⟩

def enter (a : Meter) : Meter := ⟨a.allocations, a.counters, a.frames + 1⟩
def idle (cx : Int) : Meter := ⟨0, [cx], 0⟩
def consMeter (cx : Int) : Meter := ⟨1, [cx, cx - 2], 1⟩
def collectMeter (cx scratch mark : Int) (count peak : Nat) : Meter :=
  ⟨count, [cx, scratch, mark - 2 * (count : Int)], peak⟩

def Within (start : Int) (m : Meter) (finish : Int) : Prop :=
  start - 2 * (m.allocations : Int) ≤ finish ∧ finish ≤ 0 ∧
    ∀ cx, cx ∈ m.counters → start - 2 * (m.allocations : Int) ≤ cx ∧ cx ≤ 0

theorem within_idle (cx : Int) (upper : cx ≤ 0) : Within cx (idle cx) cx := by
  refine ⟨by simp [idle], upper, ?_⟩
  intro x hx
  have same : x = cx := by simpa [idle] using hx
  subst x
  exact ⟨by simp [idle], upper⟩

theorem within_cons (cx : Int) (upper : cx ≤ 0) : Within cx (consMeter cx) (cx - 2) := by
  refine ⟨by simp [consMeter], by omega, ?_⟩
  intro x hx
  have choices : x = cx ∨ x = cx - 2 := by simpa [consMeter] using hx
  rcases choices with rfl | rfl <;> simp only [consMeter, Int.natCast_one] <;> constructor <;> omega

theorem within_enter {start finish : Int} {m : Meter} (bound : Within start m finish) :
    Within start (enter m) finish := bound

theorem within_seq {start middle finish : Int} {a b : Meter}
    (first : Within start a middle) (second : Within middle b finish) :
    Within start (seq a b) finish := by
  have cost : ((seq a b).allocations : Int) = (a.allocations : Int) + (b.allocations : Int) := by
    simp [seq]
  have nonnegativeA : 0 ≤ (a.allocations : Int) := by omega
  have nonnegativeB : 0 ≤ (b.allocations : Int) := by omega
  refine ⟨by rw [cost]; have := first.1; have := second.1; omega, second.2.1, ?_⟩
  intro cx member
  change cx ∈ a.counters ++ b.counters at member
  rw [cost]
  rcases List.mem_append.mp member with left | right
  · have bound := first.2.2 cx left
    exact ⟨by omega, bound.2⟩
  · have bound := second.2.2 cx right
    have := first.1
    exact ⟨by omega, bound.2⟩

theorem within_collect {cx scratch : Int} {mark count peak : Nat}
    (ordered : cx ≤ frontier mark) (upper : cx ≤ 0)
    (counter : scratch = cx - 2 * (count : Int)) :
    Within cx (collectMeter cx scratch (frontier mark) count peak)
      (frontier mark - 2 * (count : Int)) := by
  have markUpper : frontier mark ≤ 0 := by unfold frontier; omega
  refine ⟨by change cx - 2 * (count : Int) ≤ frontier mark - 2 * (count : Int); omega,
    by omega, ?_⟩
  intro x hx
  have cases : x = cx ∨ x = scratch ∨ x = frontier mark - 2 * (count : Int) := by
    simpa [collectMeter] using hx
  change cx - 2 * (count : Int) ≤ x ∧ x ≤ 0
  rcases cases with rfl | rfl | rfl <;> constructor <;> omega

/-- A single input allocation budget bounds all recorded frontiers, including
scratch. The budget counts cumulative allocations, not only final live cells. -/
theorem within_ram {n : Nat} {m : Meter} {finish : Int}
    (bound : Within (frontier n) m finish) (capacity : n + m.allocations ≤ 8192) :
    -16384 ≤ finish ∧ finish ≤ 0 ∧
    ∀ cx, cx ∈ m.counters → -16384 ≤ cx ∧ cx ≤ 0 := by
  have lower : -16384 ≤ frontier n - 2 * (m.allocations : Int) := by
    unfold frontier
    omega
  refine ⟨by have := bound.1; omega, bound.2.1, ?_⟩
  intro cx hc
  have bounded := bound.2.2 cx hc
  exact ⟨by omega, bounded.2⟩

end SectorLisp.Word.Metered

#print axioms SectorLisp.Word.Metered.within_seq
#print axioms SectorLisp.Word.Metered.within_collect
#print axioms SectorLisp.Word.Metered.within_ram
