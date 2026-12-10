import SectorLisp.RightGC

namespace SectorLisp.C

inductive Access where
  | read (address value : Int)
  | write (address value : Int)
  deriving DecidableEq, Repr

def Access.address : Access → Int
  | .read a _ => a
  | .write a _ => a

def consAccess (cx car cdr : Int) : List Access :=
  [.write (cx - 1) cdr, .write (cx - 2) car]

/-- Live-word execution, with an independent order choice at each recursive
node. The event list records actual read/write addresses and values in order.
Peak counts simultaneously live Gc frames; primitive Car/Cdr/Cons calls add at
most one frame above their caller and fit under the same peak at copied nodes.
An ABI byte footprint is a separate machine-refinement obligation. -/
inductive GcRun (mark : Nat) (k : Int) :
    Memory → Int → Int → GcResult → List Access → Nat → Prop where
  | done (m cx x) : frontier mark ≤ x → GcRun mark k m cx x ⟨m, cx, x⟩ [] 1
  | carFirst {m cx x rp rq ep eq dp dq} : x < frontier mark →
      GcRun mark k m cx (m x) rp ep dp →
      GcRun mark k rp.memory rp.cx (rp.memory (x + 1)) rq eq dq →
      GcRun mark k m cx x (wordCons rq.memory rq.cx rp.root rq.root k)
        ((.read x (m x) :: ep) ++ (.read (x + 1) (rp.memory (x + 1)) :: eq) ++
          consAccess rq.cx rp.root rq.root) (max dp dq + 1)
  | cdrFirst {m cx x rp rq ep eq dp dq} : x < frontier mark →
      GcRun mark k m cx (m (x + 1)) rq eq dq →
      GcRun mark k rq.memory rq.cx (rq.memory x) rp ep dp →
      GcRun mark k m cx x (wordCons rp.memory rp.cx rp.root rq.root k)
        ((.read (x + 1) (m (x + 1)) :: eq) ++ (.read x (rq.memory x) :: ep) ++
          consAccess rp.cx rp.root rq.root) (max dq dp + 1)

theorem wordGc_trace {mark k fuel m cx x out}
    (run : wordGc mark k fuel m cx x = some out) :
    ∃ events peak, GcRun mark k m cx x out events peak := by
  induction fuel generalizing m cx x out with
  | zero => simp [wordGc] at run
  | succ fuel ih =>
    by_cases test : x < frontier mark
    · cases hp : wordGc mark k fuel m cx (m x) with
      | none => simp [wordGc, test, hp] at run
      | some rp =>
        cases hq : wordGc mark k fuel rp.memory rp.cx (rp.memory (x + 1)) with
        | none => simp [wordGc, test, hp, hq] at run
        | some rq =>
          simp only [wordGc, if_pos test, hp, hq, Option.some.injEq] at run
          cases run
          obtain ⟨ep, dp, tp⟩ := ih hp
          obtain ⟨eq, dq, tq⟩ := ih hq
          exact ⟨_, _, .carFirst test tp tq⟩
    · simp only [wordGc, if_neg test, Option.some.injEq] at run
      cases run
      exact ⟨[], 1, .done _ _ _ (by omega)⟩

theorem wordGcRight_trace {mark k fuel m cx x out}
    (run : wordGcRight mark k fuel m cx x = some out) :
    ∃ events peak, GcRun mark k m cx x out events peak := by
  induction fuel generalizing m cx x out with
  | zero => simp [wordGcRight] at run
  | succ fuel ih =>
    by_cases test : x < frontier mark
    · cases hq : wordGcRight mark k fuel m cx (m (x + 1)) with
      | none => simp [wordGcRight, test, hq] at run
      | some rq =>
        cases hp : wordGcRight mark k fuel rq.memory rq.cx (rq.memory x) with
        | none => simp [wordGcRight, test, hq, hp] at run
        | some rp =>
          simp only [wordGcRight, if_pos test, hq, hp, Option.some.injEq] at run
          cases run
          obtain ⟨eq, dq, tq⟩ := ih hq
          obtain ⟨ep, dp, tp⟩ := ih hp
          exact ⟨_, _, .cdrFirst test tq tp⟩
    · simp only [wordGcRight, if_neg test, Option.some.injEq] at run
      cases run
      exact ⟨[], 1, .done _ _ _ (by omega)⟩

theorem gcRun_stops {mark k m cx x out events peak}
    (run : GcRun mark k m cx x out events peak) (stop : frontier mark ≤ x) :
    out = ⟨m, cx, x⟩ ∧ events = [] ∧ peak = 1 := by
  cases run with
  | done => exact ⟨rfl, rfl, rfl⟩
  | carFirst test => omega
  | cdrFirst test => omega

/-- Cases expose operational subexecutions without any semantic assumptions. -/
theorem gcRun_copies {mark k m cx x out events peak}
    (run : GcRun mark k m cx x out events peak) (test : x < frontier mark) :
    (∃ rp rq ep eq dp dq,
      GcRun mark k m cx (m x) rp ep dp ∧
      GcRun mark k rp.memory rp.cx (rp.memory (x + 1)) rq eq dq ∧
      out = wordCons rq.memory rq.cx rp.root rq.root k ∧
      events = ((.read x (m x) :: ep) ++ (.read (x + 1) (rp.memory (x + 1)) :: eq) ++
        consAccess rq.cx rp.root rq.root) ∧ peak = max dp dq + 1) ∨
    (∃ rp rq ep eq dp dq,
      GcRun mark k m cx (m (x + 1)) rq eq dq ∧
      GcRun mark k rq.memory rq.cx (rq.memory x) rp ep dp ∧
      out = wordCons rp.memory rp.cx rp.root rq.root k ∧
      events = ((.read (x + 1) (m (x + 1)) :: eq) ++ (.read x (rq.memory x) :: ep) ++
        consAccess rp.cx rp.root rq.root) ∧ peak = max dq dp + 1) := by
  cases run with
  | done stop => omega
  | carFirst h hp hq => exact Or.inl ⟨_, _, _, _, _, _, hp, hq, rfl, rfl, rfl⟩
  | cdrFirst h hq hp => exact Or.inr ⟨_, _, _, _, _, _, hq, hp, rfl, rfl, rfl⟩

end SectorLisp.C

#print axioms SectorLisp.C.wordGc_trace
#print axioms SectorLisp.C.wordGcRight_trace
#print axioms SectorLisp.C.gcRun_copies
