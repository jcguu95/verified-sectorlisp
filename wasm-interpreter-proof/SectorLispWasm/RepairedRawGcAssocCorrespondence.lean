import SectorLispWasm.RepairedRawGcHeapCorrespondence

namespace SectorLisp.WasmBridge.RawGcBoundary

/-- The heap-aware binding fetch transports actual typed operands, retaining
    the fact that atoms have no heap binding cell. -/
theorem relocated_binding_fetch {left right : Heap} (rename : Nat → Nat)
    (fields : ∀ address p q, left address=some (p,q) →
      right (rename address)=some (mapPtr rename p,mapPtr rename q))
    {pointer p q : Ptr} (found : Lisp.fetch left pointer=some (p,q)) :
    Lisp.fetch right (mapPtr rename pointer)=some (mapPtr rename p,mapPtr rename q) := by
  cases pointer with
  | atom symbol => cases found
  | cell address => exact fields address p q found

/-- Exact association lookup and duplicate-key precedence survive a heap
    permutation with injective pointer identity. This transports the complete
    finite lookup derivation rather than just its represented value. -/
theorem assoc_relocate {left right : Heap} (rename : Nat → Nat)
    (identity : Function.Injective (mapPtr rename))
    (fields : ∀ address p q, left address=some (p,q) →
      right (rename address)=some (mapPtr rename p,mapPtr rename q))
    {key environment result : Ptr} (source : AssemblyLisp.Assoc left key environment result) :
    AssemblyLisp.Assoc right (mapPtr rename key) (mapPtr rename environment) (mapPtr rename result) := by
  induction source with
  | hit environmentFields bindingFields =>
    exact .hit (relocated_binding_fetch rename fields environmentFields)
      (relocated_binding_fetch rename fields bindingFields)
  | miss environmentFields bindingFields different tail ih =>
    exact .miss (relocated_binding_fetch rename fields environmentFields)
      (relocated_binding_fetch rename fields bindingFields)
      (fun equal=>different (identity equal)) ih

/-- Two actual original mixed-GC outcomes preserve lookup in both directions
    under their occurrence permutation once old-prefix closure is discharged.
    This is a recursive binding caller connection, not an assumption of heap
    correspondence. Full evaluator/atomic-field transport remains separate. -/
theorem heap_collect_closed_assoc_bijection {src leftHeap rightHeap : Heap}
    {mark base leftNext rightNext : Nat} {pointer leftRoot rightRoot : Ptr}
    (left : C.HeapCollect mark src base pointer leftHeap leftNext leftRoot)
    (right : C.HeapCollect mark src base pointer rightHeap rightNext rightRoot)
    (order : mark≤base) (closed : OldClosed src mark) :
    ∃ shape, ∃ leftPlan rightPlan : Plan shape,
      leftNext=mark+shape.cells ∧ rightNext=mark+shape.cells ∧
      (∀ (key environment result : Ptr), Iff (AssemblyLisp.Assoc leftHeap key environment result)
        (AssemblyLisp.Assoc rightHeap (mapPtr (relocate leftPlan rightPlan mark) key)
          (mapPtr (relocate leftPlan rightPlan mark) environment)
          (mapPtr (relocate leftPlan rightPlan mark) result))) := by
  obtain ⟨shape,leftPlan,rightPlan,leftCount,rightCount,_,_,fields⟩:=
    heap_collect_closed_field_bijection left right order closed
  have forward : ∀ address p q, leftHeap address=some (p,q) →
      rightHeap (relocate leftPlan rightPlan mark address)=
        some (mapPtr (relocate leftPlan rightPlan mark) p,mapPtr (relocate leftPlan rightPlan mark) q) :=
    fun address p q found=>(fields address p q).mp found
  have backward : ∀ address p q, rightHeap address=some (p,q) →
      leftHeap (relocate rightPlan leftPlan mark address)=
        some (mapPtr (relocate rightPlan leftPlan mark) p,mapPtr (relocate rightPlan leftPlan mark) q) := by
    intro address p q found
    have equivalent:=fields (relocate rightPlan leftPlan mark address)
      (mapPtr (relocate rightPlan leftPlan mark) p) (mapPtr (relocate rightPlan leftPlan mark) q)
    simp only [relocate_inverse,relocate_pointer_inverse] at equivalent
    exact equivalent.mpr found
  refine ⟨shape,leftPlan,rightPlan,leftCount,rightCount,?_⟩
  intro key environment result
  constructor
  · exact assoc_relocate _ (relocate_pointer_injective _ _ _) forward
  · intro source
    have original:=assoc_relocate _ (relocate_pointer_injective _ _ _) backward source
    simpa only [relocate_pointer_inverse] using original

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.relocated_binding_fetch
#print axioms SectorLisp.WasmBridge.RawGcBoundary.assoc_relocate
#print axioms SectorLisp.WasmBridge.RawGcBoundary.heap_collect_closed_assoc_bijection
