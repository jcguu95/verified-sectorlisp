import SectorLispWasm.RepairedRawMixedGcPlacement

namespace SectorLisp.WasmBridge.RawGcBoundary

/-- Real compaction retains the placed visited shape, including exact opaque
    old-cell identities, and moves only the new allocation interval. -/
theorem placed_compact {mark base next : Nat} {heap : Heap} {pointer : Ptr} {shape : Shape}
    (source : Placed mark base next heap pointer shape) (order : mark≤base) :
    Placed mark mark (mark+(next-base)) (C.compactHeap heap mark base (next-base))
      (mapPtr (C.renumber mark base) pointer) shape := by
  induction source with
  | atom s => exact .atom s
  | old a bound =>
    change Placed _ _ _ _ (.cell (C.renumber mark base a)) _
    rw [C.renumber_old _ _ _ bound]
    exact .old a bound
  | @node address p q v w lower upper found head tail ihHead ihTail =>
    have index : base+(address-base)=address := by omega
    have rename : C.renumber mark base address=mark+(address-base) := by
      simp only [C.renumber,ite_eq_right (show ¬address<mark by omega)]
    change Placed _ _ _ _ (.cell (C.renumber mark base address)) _
    rw [rename]
    apply Placed.node (by omega) (by omega) ?_ ihHead ihTail
    rw [C.compactHeap_scratch _ _ _ _ _ (by omega),index,found]
    rfl

/-- Original mixed-order compacted heaps agree at their frontier and root
    identity. Their stored child layouts may differ and are not equated. -/
theorem heap_collect_frontier_root_unique {src leftHeap rightHeap : Heap} {mark base leftNext rightNext : Nat}
    {pointer leftRoot rightRoot : Ptr}
    (left : C.HeapCollect mark src base pointer leftHeap leftNext leftRoot)
    (right : C.HeapCollect mark src base pointer rightHeap rightNext rightRoot) :
    leftNext=rightNext ∧ leftRoot=rightRoot := by
  cases left with
  | run first =>
    cases right with
    | run second =>
      obtain ⟨count,root⟩:=logical_gc_frontier_root_unique first second
      exact ⟨by rw [count],by rw [root]⟩

/-- Arbitrary finite original mixed-order collections retain the same visited
    boundary shape after the actual compaction. This records exact old opaque
    identities, not just atom/tree values, but is not a heap-bijection theorem. -/
theorem heap_collect_same_compacted_shape {src leftHeap rightHeap : Heap} {mark base leftNext rightNext : Nat}
    {pointer leftRoot rightRoot : Ptr}
    (left : C.HeapCollect mark src base pointer leftHeap leftNext leftRoot)
    (right : C.HeapCollect mark src base pointer rightHeap rightNext rightRoot) (order : mark≤base) :
    ∃ shape, Placed mark mark leftNext leftHeap leftRoot shape ∧
      Placed mark mark rightNext rightHeap rightRoot shape := by
  cases left with
  | run first =>
    cases right with
    | run second =>
      obtain ⟨shape,leftPlaced,rightPlaced⟩:=logical_gc_same_placed_shape first second (Nat.le_refl _)
      exact ⟨shape,placed_compact leftPlaced order,placed_compact rightPlaced order⟩

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.placed_compact
#print axioms SectorLisp.WasmBridge.RawGcBoundary.heap_collect_frontier_root_unique
#print axioms SectorLisp.WasmBridge.RawGcBoundary.heap_collect_same_compacted_shape
