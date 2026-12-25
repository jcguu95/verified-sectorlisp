import SectorLisp.AtomBounds

namespace SectorLisp

theorem pow2_positive (n : Nat) : 0 < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

theorem pow2_mono {a b : Nat} (order : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  induction b with
  | zero =>
    have eq : a = 0 := by omega
    subst a
    exact Nat.le_refl _
  | succ b ih =>
    by_cases lower : a ≤ b
    · have bound := ih lower
      rw [Nat.pow_succ]
      omega
    · have eq : a = b + 1 := by omega
      subst a
      exact Nat.le_refl _

/-- Chronological cons edges bound the unfolded tree, including shared DAGs.
The exponential bound is deliberately a worst-case sufficient resource bound. -/
theorem heap_tree_bounds {h : Heap} (ordered : HeapOrdered h) {p v}
    (tree : Represents h p v) :
    ∀ next, OldPtr next p → v.cells < 2 ^ next ∧ v.depth ≤ next := by
  induction tree with
  | atom s =>
    intro next live
    exact ⟨pow2_positive next, by change 0 ≤ next; omega⟩
  | @cons a p q x y found hp hq ihp ihq =>
    intro next live
    have earlier := ordered a p q found
    have bp := ihp a earlier.1
    have bq := ihq a earlier.2
    have order : a + 1 ≤ next := by change a < next at live; omega
    have exponential := pow2_mono order
    have cells : (Value.cons x y).cells < 2 ^ (a + 1) := by
      simp only [Value.cells, Nat.pow_succ]
      omega
    have depth : (Value.cons x y).depth ≤ a + 1 := by
      change max x.depth y.depth + 1 ≤ a + 1
      have bound := Nat.max_le.mpr ⟨bp.2, bq.2⟩
      omega
    exact ⟨Nat.lt_of_lt_of_le cells exponential, Nat.le_trans depth order⟩

theorem valueAtoms_int32 (v : Value) : ValueAtoms 2147483647 v ↔ C.AtomsFit32 v := by
  induction v with
  | atom s => rfl
  | cons x y ihx ihy => simp only [ValueAtoms, C.AtomsFit32, ihx, ihy]

/-- The input heap frontier supplies a GC depth and expansion bound before
collection, without assuming a returned tree or successful collector run. -/
theorem live_tree_resource_bound {h : Heap} {next : Nat} (valid : HeapInvariant h next)
    (atoms : HeapAtoms 2147483647 h) {p : Ptr} (live : OldPtr next p)
    (root : PtrAtoms 2147483647 p) :
    ∃ v, Represents h p v ∧ C.AtomsFit32 v ∧ v.cells < 2 ^ next ∧ v.depth ≤ next := by
  obtain ⟨v, tree⟩ := heapInvariant_represents valid live
  have bounded := heap_tree_bounds valid.ordered tree next live
  exact ⟨v, tree, (valueAtoms_int32 v).mp (heapAtoms_tree atoms root tree), bounded⟩

end SectorLisp

#print axioms SectorLisp.heap_tree_bounds
#print axioms SectorLisp.live_tree_resource_bound
