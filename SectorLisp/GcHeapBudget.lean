import SectorLisp.HeapTreeBounds

namespace SectorLisp.Word
open C

/-- A conservative pre-call budget from the heap frontier alone. Frame bytes
remain an explicit ABI parameter, not an assumed machine-stack proof. -/
structure HeapGcBudget (next fuel frameBytes availableBytes : Nat) : Prop where
  fuel : next < fuel
  scratch : next + 2 ^ next ≤ 8192
  stack : frameBytes * (next + 1) ≤ availableBytes

/-- Every recursive order policy terminates within a budget established before
GC. No returned value, successful execution or semantic preservation premise is
required. The conclusion also includes the actual move and whole heap layout. -/
theorem policy_collect_from_heap_budget (choose : OrderPolicy)
    {st : State} {h : Lisp.State} {p : Ptr} {mark fuel frameBytes availableBytes : Nat}
    (matched : Matches st h) (valid : Lisp.Valid h) (order : mark ≤ h.next)
    (atoms : HeapAtoms 2147483647 h.heap) (live : OldPtr h.next p)
    (root : PtrAtoms 2147483647 p)
    (budget : HeapGcBudget h.next fuel frameBytes availableBytes) :
    ∃ (out : GcResult) (events : List Access) (peak count : Nat)
      (h' : Lisp.State) (root' : Ptr) (v : Value),
      wordGcPolicy choose mark (frontier mark - st.cx) fuel [] st.memory st.cx
        (encodePtr p) = some out ∧
      CheckedGcRun mark (frontier mark - st.cx) st.memory st.cx (encodePtr p)
        out events peak ∧
      Collect mark st (encodePtr p)
        ⟨(move (2 * count) out.memory (frontier mark) st.cx).memory,
          frontier mark - 2 * (count : Int)⟩ out.root ∧
      Matches ⟨(move (2 * count) out.memory (frontier mark) st.cx).memory,
          frontier mark - 2 * (count : Int)⟩ h' ∧
      HeapCollect mark h.heap h.next p h'.heap h'.next root' ∧
      out.root = encodePtr root' ∧ Lisp.Valid h' ∧ OldPtr h'.next root' ∧
      HeapAtoms 2147483647 h'.heap ∧ PtrAtoms 2147483647 root' ∧
      Represents h.heap p v ∧ Represents h'.heap root' v ∧
      OldAgree h.heap h'.heap mark ∧ Events32 events ∧
      Int32Safe out.cx ∧ Int32Safe out.root ∧
      (∀ event, event ∈ events → -16384 ≤ event.address ∧ event.address < 16384) ∧
      (∀ i : Nat, i < 2 * count →
        (-16384 ≤ st.cx - (i + 1 : Nat) ∧ st.cx - (i + 1 : Nat) < 16384) ∧
        (-16384 ≤ frontier mark - (i + 1 : Nat) ∧
          frontier mark - (i + 1 : Nat) < 16384)) ∧
      frameBytes * peak ≤ availableBytes ∧ count < 2 ^ h.next ∧
      h'.next = mark + count ∧ h'.next ≤ 8192 := by
  obtain ⟨v, tree, fit, size, depth⟩ := live_tree_resource_bound valid atoms live root
  have capacity : h.next + v.cells ≤ 8192 := by have := budget.scratch; omega
  have stack : frameBytes * (v.depth + 1) ≤ availableBytes :=
    Nat.le_trans (Nat.mul_le_mul_left frameBytes (by omega)) budget.stack
  have closed := heapOrdered_oldClosed valid.ordered mark
  obtain ⟨out, events, peak, next, exec, checked, ints, safeCx, safeRoot, ram,
      frames, scratchCx, lower, upper, encodedTree⟩ :=
    policy_gc_finite choose (fuel := fuel) matched.2 closed order valid.fresh tree
      (by have := budget.fuel; omega) capacity fit frameBytes availableBytes stack
  obtain ⟨heap', next', root', count, collected, rootEq, cxEq, nextEq, layout,
      valid', live', tree', agree, countBound⟩ :=
    word_gc_heapCollect valid matched.2 order tree (checked_gc_erases checked)
  have counter : out.cx = st.cx - 2 * (count : Int) := by
    rw [matched.1, cxEq]
    unfold frontier
    simp only [Int.natCast_add]
    omega
  have postCx : frontier mark - 2 * (count : Int) = frontier next' := by
    rw [nextEq]
    unfold frontier
    simp only [Int.natCast_add]
    omega
  have moveBounds : ∀ i : Nat, i < 2 * count →
      (-16384 ≤ st.cx - (i + 1 : Nat) ∧ st.cx - (i + 1 : Nat) < 16384) ∧
      (-16384 ≤ frontier mark - (i + 1 : Nat) ∧
        frontier mark - (i + 1 : Nat) < 16384) := by
    intro i hi
    rw [matched.1]
    apply move_access_bounds (2 * count) (frontier mark) (frontier h.next) (-16384) 16384
      (by unfold frontier; omega) (by unfold frontier; simp only [Int.natCast_mul]; omega)
      (by unfold frontier; omega) i hi
  have bounded' := heapCollect_atoms collected atoms root
  rw [← matched.1] at exec checked
  refine ⟨out, events, peak, count, ⟨heap', next'⟩, root', v, exec, checked,
    .run (checked_gc_erases checked) counter,
    ⟨postCx, ?_⟩, collected, rootEq, valid', live', bounded'.1, bounded'.2,
    tree, tree', agree, ints, safeCx, safeRoot, ram, moveBounds, frames, ?_, nextEq, ?_⟩
  · change SourceLayout (move (2 * count) out.memory (frontier mark) st.cx).memory heap'
    rw [matched.1]
    exact layout
  · omega
  · change next' ≤ 8192
    omega

end SectorLisp.Word

#print axioms SectorLisp.Word.policy_collect_from_heap_budget
