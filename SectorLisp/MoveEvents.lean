import SectorLisp.GcActualBounds

namespace SectorLisp.C

/-- Actual read/write values and updated memory in every descending move step. -/
inductive MoveRun : Nat → Memory → Int → Int → MoveResult → List Access → Prop where
  | done (m a b) : MoveRun 0 m a b ⟨m, a, b⟩ []
  | step {n m a b out events} :
      MoveRun n (store m (a - 1) (m (b - 1))) (a - 1) (b - 1) out events →
      MoveRun (n + 1) m a b out
        (.read (b - 1) (m (b - 1)) :: .write (a - 1) (m (b - 1)) :: events)

def SourceValues32 (m : Memory) (b : Int) (n : Nat) : Prop :=
  ∀ i : Nat, i < n → Int32Safe (m (b - (i + 1 : Nat)))

theorem moveRun_output {n m a b out events} (run : MoveRun n m a b out events) :
    out = move n m a b := by
  induction run with
  | done m a b => rfl
  | step rest ih => exact ih

theorem moveRun_exists (n : Nat) (m : Memory) (a b : Int) :
    ∃ events, MoveRun n m a b (move n m a b) events := by
  induction n generalizing m a b with
  | zero => exact ⟨[], .done m a b⟩
  | succ n ih =>
    obtain ⟨events, rest⟩ := ih (store m (a - 1) (m (b - 1))) (a - 1) (b - 1)
    exact ⟨_, .step rest⟩

theorem sourceValues32_step {n : Nat} {m : Memory} {a b : Int}
    (order : b ≤ a) (values : SourceValues32 m b (n + 1)) :
    SourceValues32 (store m (a - 1) (m (b - 1))) (b - 1) n := by
  intro i hi
  have value := values (i + 1) (by omega)
  have address : (b - 1) - (i + 1 : Nat) = b - (i + 1 + 1 : Nat) := by omega
  have untouched : (b - 1) - (i + 1 : Nat) ≠ a - 1 := by omega
  simp only [store]
  rw [if_neg untouched, address]
  exact value

/-- Bounds on the actual events, including overlapping source/destination
ranges and values loaded after earlier stores. -/
theorem moveRun_ram {n m a b out events} (run : MoveRun n m a b out events)
    (order : b ≤ a) (lower : -16384 ≤ b - n) (upper : a ≤ 16384) :
    ∀ event, event ∈ events → -16384 ≤ event.address ∧ event.address < 16384 := by
  induction run with
  | done => intro event member; cases member
  | @step n m a b out events rest ih =>
    have tail := ih (by omega) (by omega) (by omega)
    intro event member
    rcases List.mem_cons.mp member with rfl | member
    · simp only [Access.address]; constructor <;> omega
    · rcases List.mem_cons.mp member with rfl | member
      · simp only [Access.address]; constructor <;> omega
      · exact tail event member

theorem moveRun_events32 {n m a b out events} (run : MoveRun n m a b out events)
    (order : b ≤ a) (lower : -16384 ≤ b - n) (upper : a ≤ 16384)
    (values : SourceValues32 m b n) : Events32 events := by
  induction run with
  | done => exact events32_nil
  | @step n m a b out events rest ih =>
    have value : Int32Safe (m (b - 1)) := by
      have head := values 0 (by omega)
      simpa only [Nat.zero_add, Int.natCast_one] using head
    have safeB : Int32Safe (b - 1) := by unfold Int32Safe; constructor <;> omega
    have safeA : Int32Safe (a - 1) := by unfold Int32Safe; constructor <;> omega
    exact events32_cons (event := .read (b - 1) (m (b - 1))) ⟨safeB, value⟩
      (events32_cons (event := .write (a - 1) (m (b - 1))) ⟨safeA, value⟩
        (ih (by omega) (by omega) (by omega) (sourceValues32_step order values)))

/-- The exact counted trace implements the original C while-loop guard. -/
theorem moveRun_loop {n m a b out events} (run : MoveRun n m a b out events) :
    MoveLoop (b - n) m a b out := by
  rw [moveRun_output run]
  exact move_loop n m a b

end SectorLisp.C

#print axioms SectorLisp.C.moveRun_output
#print axioms SectorLisp.C.moveRun_exists
#print axioms SectorLisp.C.sourceValues32_step
#print axioms SectorLisp.C.moveRun_ram
#print axioms SectorLisp.C.moveRun_events32
#print axioms SectorLisp.C.moveRun_loop
