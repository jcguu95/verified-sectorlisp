import SectorLisp.GC

namespace SectorLisp

structure CopyResult where
  heap : Heap
  next : Nat
  root : Ptr

/-- Executable, fuel-bounded recursive copying into a fresh destination region.
Fuel bounds recursion depth, not the number of allocations; sharing is expanded.
A zero-fuel, missing-cell or nonfresh-allocation execution returns `none`. -/
def copy (src : Heap) (mark : Nat) : Nat → Heap → Nat → Ptr → Option CopyResult
  | 0, _, _, _ => none
  | _fuel + 1, h, next, .atom s => some ⟨h, next, .atom s⟩
  | fuel + 1, h, next, .cell a =>
    if a < mark then some ⟨h, next, .cell a⟩ else
      match src a with
      | none => none
      | some (p, q) =>
        match copy src mark fuel h next p with
        | none => none
        | some rp =>
          match copy src mark fuel rp.heap rp.next q with
          | none => none
          | some rq =>
            if rq.heap rq.next = none ∧ mark ≤ rq.next then
              some ⟨write rq.heap rq.next (rp.root, rq.root), rq.next + 1, .cell rq.next⟩
            else none

theorem copy_collect {src : Heap} {mark fuel h next p r}
    (hr : copy src mark fuel h next p = some r) :
    Collect src mark h p r.heap r.root := by
  induction fuel generalizing h next p r with
  | zero => simp [copy] at hr
  | succ fuel ih =>
    cases p with
    | atom s =>
      simp only [copy, Option.some.injEq] at hr
      cases hr
      exact .atom h s
    | cell a =>
      by_cases ha : a < mark
      · simp only [copy, if_pos ha, Option.some.injEq] at hr
        cases hr
        exact .old h a ha
      · cases hc : src a with
        | none => simp [copy, ha, hc] at hr
        | some cell =>
          rcases cell with ⟨p, q⟩
          cases hp : copy src mark fuel h next p with
          | none => simp [copy, ha, hc, hp] at hr
          | some rp =>
            cases hq : copy src mark fuel rp.heap rp.next q with
            | none => simp [copy, ha, hc, hp, hq] at hr
            | some rq =>
              by_cases hf : rq.heap rq.next = none ∧ mark ≤ rq.next
              · simp only [copy, if_neg ha, hc, hp, hq, if_pos hf,
                  Option.some.injEq] at hr
                cases hr
                exact .copy (by omega) hc (ih hp) (ih hq) hf.1 hf.2
              · simp [copy, ha, hc, hp, hq, hf] at hr

/-- Every successful executable copying run preserves the represented tree. -/
theorem copy_preserves {src : Heap} {mark : Nat}
    (closed : OldClosed src mark) {fuel h next p r}
    (run : copy src mark fuel h next p = some r)
    (agree : OldAgree src h mark) {v} (hv : Represents src p v) :
    Represents r.heap r.root v :=
  collect_preserves closed (copy_collect run) agree hv

/-- A shared DAG: leaf at 0, list tail at 1, list root at 2. -/
def sharedHeap : Heap := fun a =>
  if a = 0 then some (.atom 1, .atom 0) else
  if a = 1 then some (.cell 0, .atom 0) else
  if a = 2 then some (.cell 0, .cell 1) else none

def sharedValue : Value :=
  .cons (.cons (.atom 1) (.atom 0))
    (.cons (.cons (.atom 1) (.atom 0)) (.atom 0))

theorem shared_represents : Represents sharedHeap (.cell 2) sharedValue := by
  apply Represents.cons (p := .cell 0) (q := .cell 1)
  · rfl
  · exact .cons rfl (.atom 1) (.atom 0)
  · exact .cons rfl (.cons rfl (.atom 1) (.atom 0)) (.atom 0)

def copiedShared : CopyResult :=
  ⟨write (write (write (write sharedHeap 3 (.atom 1, .atom 0))
    4 (.atom 1, .atom 0)) 5 (.cell 4, .atom 0)) 6 (.cell 3, .cell 5), 7, .cell 6⟩

/-- Nonvacuity: the executable collector actually produces this result. -/
theorem copy_shared_runs : copy sharedHeap 0 4 sharedHeap 3 (.cell 2) =
    some copiedShared := by rfl

theorem copied_shared_represents :
    Represents copiedShared.heap copiedShared.root sharedValue := by
  apply copy_preserves (src := sharedHeap) (mark := 0) _ copy_shared_runs _ shared_represents
  · intro a p q ha
    omega
  · intro a ha
    omega

/-- The copied aliases have different addresses despite equal tree contents. -/
theorem sharing_not_preserved :
    sharedHeap 2 = some (.cell 0, .cell 1) ∧
    sharedHeap 1 = some (.cell 0, .atom 0) ∧
    copiedShared.heap 6 = some (.cell 3, .cell 5) ∧
    copiedShared.heap 5 = some (.cell 4, .atom 0) ∧
    (Ptr.cell 3 ≠ Ptr.cell 4) := by decide

end SectorLisp

#print axioms SectorLisp.copy_collect
#print axioms SectorLisp.copy_preserves
#print axioms SectorLisp.copy_shared_runs
#print axioms SectorLisp.copied_shared_represents
#print axioms SectorLisp.sharing_not_preserved
