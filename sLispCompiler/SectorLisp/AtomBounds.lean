import SectorLisp.WordRefinement

namespace SectorLisp

/-- An atom-code bound, separate from cons liveness and symbol-table validity. -/
def PtrAtoms (limit : Nat) : Ptr → Prop
  | .atom s => s ≤ limit
  | .cell _ => True

def ValueAtoms (limit : Nat) : Value → Prop
  | .atom s => s ≤ limit
  | .cons x y => ValueAtoms limit x ∧ ValueAtoms limit y

def HeapAtoms (limit : Nat) (h : Heap) : Prop :=
  ∀ a p q, h a = some (p, q) → PtrAtoms limit p ∧ PtrAtoms limit q

theorem ptrAtoms_map (limit : Nat) (f : Nat → Nat) (p : Ptr) :
    PtrAtoms limit (mapPtr f p) ↔ PtrAtoms limit p := by
  cases p <;> rfl

theorem heapAtoms_write {limit h next p q} (bounded : HeapAtoms limit h)
    (hp : PtrAtoms limit p) (hq : PtrAtoms limit q) :
    HeapAtoms limit (write h next (p, q)) := by
  intro a u v found
  by_cases same : a = next
  · subst a
    have fields : (p, q) = (u, v) := by simpa [write] using found
    cases fields
    exact ⟨hp, hq⟩
  · exact bounded a u v (by simpa [write, same] using found)

theorem heapAtoms_tree {limit h p v} (bounded : HeapAtoms limit h)
    (root : PtrAtoms limit p) (tree : Represents h p v) : ValueAtoms limit v := by
  induction tree with
  | atom s => exact root
  | @cons a p q x y fields hp hq ihp ihq =>
    have inputs := bounded a p q fields
    exact ⟨ihp inputs.1, ihq inputs.2⟩

theorem logical_gc_atoms {limit src mark h next p r}
    (run : LogicalGc src mark h next p r) (source : HeapAtoms limit src) :
    HeapAtoms limit h → PtrAtoms limit p → HeapAtoms limit r.heap ∧ PtrAtoms limit r.root := by
  induction run with
  | atom h next s => intro bounded root; exact ⟨bounded, root⟩
  | old h next a old => intro bounded root; exact ⟨bounded, trivial⟩
  | @carFirst h next a p q rp rq new fields hp hq ihp ihq =>
    intro bounded root
    have inputs := source a p q fields
    obtain ⟨boundedP, rootP⟩ := ihp bounded inputs.1
    obtain ⟨boundedQ, rootQ⟩ := ihq boundedP inputs.2
    exact ⟨heapAtoms_write boundedQ rootP rootQ, trivial⟩
  | @cdrFirst h next a p q rp rq new fields hq hp ihq ihp =>
    intro bounded root
    have inputs := source a p q fields
    obtain ⟨boundedQ, rootQ⟩ := ihq bounded inputs.2
    obtain ⟨boundedP, rootP⟩ := ihp boundedQ inputs.1
    exact ⟨heapAtoms_write boundedP rootP rootQ, trivial⟩

theorem compactHeap_atoms {limit h mark base count} (bounded : HeapAtoms limit h) :
    HeapAtoms limit (C.compactHeap h mark base count) := by
  intro a p q found
  by_cases old : a < mark
  · exact bounded a p q (by simpa [C.compactHeap, old] using found)
  · by_cases copied : a < mark + count
    · cases fields : h (base + (a - mark)) with
      | none => simp [C.compactHeap, old, copied, fields] at found
      | some cell =>
        have mapped : C.mapCell (C.renumber mark base) cell = (p, q) := by
          simpa [C.compactHeap, old, copied, fields] using found
        have inputs := bounded _ cell.1 cell.2 fields
        cases mapped
        exact ⟨(ptrAtoms_map _ _ _).mpr inputs.1, (ptrAtoms_map _ _ _).mpr inputs.2⟩
    · simp [C.compactHeap, old, copied] at found

theorem heapCollect_atoms {limit mark h next p h' next' root}
    (run : C.HeapCollect mark h next p h' next' root)
    (bounded : HeapAtoms limit h) (input : PtrAtoms limit p) :
    HeapAtoms limit h' ∧ PtrAtoms limit root := by
  cases run with
  | @run r logical =>
    obtain ⟨output, rootBound⟩ := logical_gc_atoms logical bounded bounded input
    exact ⟨compactHeap_atoms output, (ptrAtoms_map _ _ _).mpr rootBound⟩

namespace Lisp

def ReadAtoms (limit : Nat) (events : List IoEvent) : Prop :=
  ∀ value, IoEvent.readObject value ∈ events → ValueAtoms limit value

theorem readAtoms_append {limit xs ys} (bounded : ReadAtoms limit (xs ++ ys)) :
    ReadAtoms limit xs ∧ ReadAtoms limit ys := by
  constructor
  · intro value mem; exact bounded value (List.mem_append.mpr (Or.inl mem))
  · intro value mem; exact bounded value (List.mem_append.mpr (Or.inr mem))

theorem fetch_atoms {limit h x p q} (bounded : HeapAtoms limit h)
    (fields : fetch h x = some (p, q)) : PtrAtoms limit p ∧ PtrAtoms limit q := by
  cases x with
  | atom s => cases fields
  | cell a => exact bounded a p q fields

theorem buildTree_atoms {limit st st' value root} (run : BuildTree st value st' root) :
    HeapAtoms limit st.heap → ValueAtoms limit value →
      HeapAtoms limit st'.heap ∧ PtrAtoms limit root := by
  induction run with
  | atom st s => intro heap value; exact ⟨heap, value⟩
  | @cons st st1 st2 x y p q hp hq ihp ihq =>
    intro heap value
    obtain ⟨heapP, rootP⟩ := ihp heap value.1
    obtain ⟨heapQ, rootQ⟩ := ihq heapP value.2
    exact ⟨heapAtoms_write heapQ rootP rootQ, trivial⟩

theorem assoc_atoms {limit h x env result} (run : Assoc h x env result)
    (bounded : HeapAtoms limit h) : PtrAtoms limit result := by
  induction run with
  | nil => change 0 ≤ limit; omega
  | hit fields binding => exact (fetch_atoms bounded binding).2
  | miss fields binding different tail ih => exact ih

theorem pairlis_atoms {limit st st' params args env root}
    (run : Pairlis st params args env st' root) :
    HeapAtoms limit st.heap → PtrAtoms limit env → HeapAtoms limit st'.heap ∧ PtrAtoms limit root := by
  induction run with
  | nil st args env => intro bounded root; exact ⟨bounded, root⟩
  | @bindingFirst st st1 st2 params args env p ps q qs tail fp fq allocated recursive ih =>
    intro bounded environment
    have hp := (fetch_atoms bounded fp).1
    have hq := (fetch_atoms bounded fq).1
    subst st1
    obtain ⟨heapTail, rootTail⟩ := ih (heapAtoms_write bounded hp hq) environment
    exact ⟨heapAtoms_write heapTail trivial rootTail, trivial⟩
  | @tailFirst st st1 params args env p ps q qs tail fp fq recursive ih =>
    intro bounded environment
    have hp := (fetch_atoms bounded fp).1
    have hq := (fetch_atoms bounded fq).1
    obtain ⟨heapTail, rootTail⟩ := ih bounded environment
    exact ⟨heapAtoms_write (heapAtoms_write heapTail hp hq) trivial rootTail, trivial⟩

end Lisp
end SectorLisp

#print axioms SectorLisp.logical_gc_atoms
#print axioms SectorLisp.heapCollect_atoms
#print axioms SectorLisp.Lisp.buildTree_atoms
#print axioms SectorLisp.Lisp.pairlis_atoms
