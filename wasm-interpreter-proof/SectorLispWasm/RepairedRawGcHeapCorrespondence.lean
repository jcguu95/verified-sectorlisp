import SectorLispWasm.RepairedRawGcFetchCorrespondence
import SectorLispWasm.RepairedRawGcCompactedLayout

namespace SectorLisp.WasmBridge.RawGcBoundary

/-- Original mixed-order collection retains the entire old prefix, including
    absent cells. This follows from actual writes and compaction, without closure. -/
theorem heap_collect_old_agree {src out : Heap} {mark base next : Nat} {pointer root : Ptr}
    (source : C.HeapCollect mark src base pointer out next root) (order : mark≤base) :
    OldAgree src out mark := by
  cases source with
  | run copied =>
    intro address old
    exact (C.compactHeap_oldAgree _ _ _ _ address old).trans
      (logical_gc_heap_frame copied address (Or.inl (by omega)))

/-- Every compacted outcome has no allocated cell at or beyond its frontier. -/
theorem heap_collect_fresh {src out : Heap} {mark base next : Nat} {pointer root : Ptr}
    (source : C.HeapCollect mark src base pointer out next root) : FreshFrom out next := by
  cases source with
  | run copied => exact C.compactHeap_fresh _ _ _ _

/-- Old pointers retain identity under the actual new-node permutation. -/
theorem relocate_old_pointer {shape : Shape} (left right : Plan shape) (mark : Nat)
    {pointer : Ptr} (old : OldPtr mark pointer) : mapPtr (relocate left right mark) pointer=pointer := by
  cases pointer with
  | atom => rfl
  | cell address =>
    change Ptr.cell (relocate left right mark address)=Ptr.cell address
    rw [relocate_outside left right mark address (Or.inl old)]

/-- Exact field transport for all addresses follows from actual allocation
    layouts, old-prefix agreement and source closure. Closure is explicit and
    necessary here; the finite non-closed counterexample is not excluded silently. -/
theorem laid_out_closed_heap_fetch {src leftHeap rightHeap : Heap} {mark address : Nat}
    {shape : Shape} {left right : Plan shape} {leftRoot rightRoot p q : Ptr}
    (source : LaidOut mark leftHeap mark leftRoot left)
    (target : LaidOut mark rightHeap mark rightRoot right)
    (leftOld : OldAgree src leftHeap mark) (rightOld : OldAgree src rightHeap mark)
    (fresh : FreshFrom leftHeap (mark+shape.cells)) (closed : OldClosed src mark)
    (found : leftHeap address=some (p,q)) :
    rightHeap (relocate left right mark address)=
      some (mapPtr (relocate left right mark) p,mapPtr (relocate left right mark) q) := by
  by_cases old : address<mark
  · have original := (leftOld address old).symm.trans found
    obtain ⟨head,tail⟩:=closed address p q old original
    rw [relocate_outside left right mark address (Or.inl old),
      relocate_old_pointer left right mark head,relocate_old_pointer left right mark tail,
      rightOld address old]
    exact original
  · by_cases upper : address<mark+shape.cells
    · exact laid_out_new_region_fetch source target (Nat.le_refl _) (by omega) upper found
    · have empty:=fresh address (by omega)
      rw [empty] at found
      cases found

/-- Any two genuine original mixed-order outcomes have a global two-sided
    heap-field bijection when the original old prefix is closed. No equality
    between their distinct new allocation orders or represented-tree premise
    is imposed. Initialized callers must still discharge the closure duty. -/
theorem heap_collect_closed_field_bijection {src leftHeap rightHeap : Heap} {mark base leftNext rightNext : Nat}
    {pointer leftRoot rightRoot : Ptr}
    (left : C.HeapCollect mark src base pointer leftHeap leftNext leftRoot)
    (right : C.HeapCollect mark src base pointer rightHeap rightNext rightRoot)
    (order : mark≤base) (closed : OldClosed src mark) :
    ∃ shape, ∃ leftPlan rightPlan : Plan shape,
      leftNext=mark+shape.cells ∧ rightNext=mark+shape.cells ∧
      LaidOut mark leftHeap mark leftRoot leftPlan ∧ LaidOut mark rightHeap mark rightRoot rightPlan ∧
      (∀ (address : Nat) (p q : Ptr), Iff (leftHeap address=some (p,q))
        (rightHeap (relocate leftPlan rightPlan mark address)=
          some (mapPtr (relocate leftPlan rightPlan mark) p,mapPtr (relocate leftPlan rightPlan mark) q))) := by
  obtain ⟨shape,leftPlan,rightPlan,leftCount,rightCount,leftLayout,rightLayout,_,_⟩:=
    heap_collect_node_bijection left right order
  have leftOld:=heap_collect_old_agree left order
  have rightOld:=heap_collect_old_agree right order
  have leftFresh:=heap_collect_fresh left
  have rightFresh:=heap_collect_fresh right
  rw [leftCount] at leftFresh
  rw [rightCount] at rightFresh
  refine ⟨shape,leftPlan,rightPlan,leftCount,rightCount,leftLayout,rightLayout,?_⟩
  intro address p q
  constructor
  · exact laid_out_closed_heap_fetch leftLayout rightLayout leftOld rightOld leftFresh closed
  · intro found
    have original:=laid_out_closed_heap_fetch rightLayout leftLayout rightOld leftOld rightFresh closed found
    simpa only [relocate_inverse,relocate_pointer_inverse] using original

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.heap_collect_old_agree
#print axioms SectorLisp.WasmBridge.RawGcBoundary.heap_collect_fresh
#print axioms SectorLisp.WasmBridge.RawGcBoundary.relocate_old_pointer
#print axioms SectorLisp.WasmBridge.RawGcBoundary.laid_out_closed_heap_fetch
#print axioms SectorLisp.WasmBridge.RawGcBoundary.heap_collect_closed_field_bijection
