import SectorLispWasm.RepairedRawGcAllocationLayout

namespace SectorLisp.WasmBridge.RawGcBoundary

/-- Actual compaction retains the traversal plan and every disjoint child
    allocation interval. The old region is opaque; no global liveness is assumed. -/
theorem laid_out_compact {shape : Shape} {plan : Plan shape} {mark start base count : Nat}
    {heap : Heap} {pointer : Ptr} (source : LaidOut mark heap base pointer plan) :
    mark≤start → start≤base → base+shape.cells≤start+count →
      LaidOut mark (C.compactHeap heap mark start count) (mark+(base-start))
        (mapPtr (C.renumber mark start) pointer) plan := by
  induction source with
  | atom base s => intro order lower upper;exact .atom _ s
  | old base a bound =>
    intro order lower upper
    change LaidOut _ _ _ (.cell (C.renumber mark start a)) _
    rw [C.renumber_old _ _ _ bound]
    exact .old _ a bound
  | @carFirst v w base p q head tail first second found ihHead ihTail =>
    intro order lower upper
    have headFinal:=ihHead order lower (by simp only [Shape.cells] at upper;omega)
    have tailFinal:=ihTail order (by omega) (by simp only [Shape.cells] at upper;omega)
    have shift : mark+(base+v.cells-start)=mark+(base-start)+v.cells := by omega
    rw [shift] at tailFinal
    have rename : C.renumber mark start (base+v.cells+w.cells)=mark+(base-start)+v.cells+w.cells := by
      simp only [C.renumber,ite_eq_right (show ¬base+v.cells+w.cells<mark by omega)]
      omega
    have index : start+(base+v.cells+w.cells-start)=base+v.cells+w.cells := by omega
    have lookup : C.compactHeap heap mark start count (mark+(base-start)+v.cells+w.cells)=
        some (mapPtr (C.renumber mark start) p,mapPtr (C.renumber mark start) q) := by
      have address : mark+(base-start)+v.cells+w.cells=mark+(base+v.cells+w.cells-start) := by omega
      rw [address,C.compactHeap_scratch _ _ _ _ _ (by simp only [Shape.cells] at upper;omega),index,found]
      rfl
    change LaidOut _ _ _ (.cell (C.renumber mark start (base+v.cells+w.cells))) _
    rw [rename]
    exact .carFirst headFinal tailFinal lookup
  | @cdrFirst v w base p q head tail first second found ihHead ihTail =>
    intro order lower upper
    have headFinal:=ihHead order (by omega) (by simp only [Shape.cells] at upper;omega)
    have tailFinal:=ihTail order lower (by simp only [Shape.cells] at upper;omega)
    have shift : mark+(base+w.cells-start)=mark+(base-start)+w.cells := by omega
    rw [shift] at headFinal
    have rename : C.renumber mark start (base+v.cells+w.cells)=mark+(base-start)+v.cells+w.cells := by
      simp only [C.renumber,ite_eq_right (show ¬base+v.cells+w.cells<mark by omega)]
      omega
    have index : start+(base+v.cells+w.cells-start)=base+v.cells+w.cells := by omega
    have lookup : C.compactHeap heap mark start count (mark+(base-start)+v.cells+w.cells)=
        some (mapPtr (C.renumber mark start) p,mapPtr (C.renumber mark start) q) := by
      have address : mark+(base-start)+v.cells+w.cells=mark+(base+v.cells+w.cells-start) := by omega
      rw [address,C.compactHeap_scratch _ _ _ _ _ (by simp only [Shape.cells] at upper;omega),index,found]
      rfl
    change LaidOut _ _ _ (.cell (C.renumber mark start (base+v.cells+w.cells))) _
    rw [rename]
    exact .cdrFirst headFinal tailFinal lookup

/-- Each original mixed-order HeapCollect derives its actual compacted
    allocation plan, contiguous node region and exact finite visited shape. -/
theorem heap_collect_allocation_layout {src out : Heap} {mark base next : Nat} {pointer root : Ptr}
    (source : C.HeapCollect mark src base pointer out next root) (order : mark≤base) :
    ∃ shape, ∃ plan : Plan shape, Visit src mark pointer shape ∧ next=mark+shape.cells ∧
      LaidOut mark out mark root plan := by
  cases source with
  | run copied =>
    obtain ⟨shape,plan,visited,count,layout⟩:=logical_gc_allocation_layout copied
    have shifted:=laid_out_compact layout (count:=shape.cells) order (Nat.le_refl _) (Nat.le_refl _)
    simp only [Nat.sub_self,Nat.add_zero] at shifted
    refine ⟨shape,plan,visited,by omega,?_⟩
    simpa only [count,Nat.add_sub_cancel_left] using shifted

/-- Any two original mixed-order collections yield plans for the same node
    occurrences. Those plans define an explicit bijection between compacted
    node addresses; old addresses outside the node interval retain identity.
    The full heap-field and recursive evaluator relation remains separate. -/
theorem heap_collect_node_bijection {src leftHeap rightHeap : Heap} {mark base leftNext rightNext : Nat}
    {pointer leftRoot rightRoot : Ptr}
    (left : C.HeapCollect mark src base pointer leftHeap leftNext leftRoot)
    (right : C.HeapCollect mark src base pointer rightHeap rightNext rightRoot) (order : mark≤base) :
    ∃ shape, ∃ leftPlan rightPlan : Plan shape,
      leftNext=mark+shape.cells ∧ rightNext=mark+shape.cells ∧
      LaidOut mark leftHeap mark leftRoot leftPlan ∧ LaidOut mark rightHeap mark rightRoot rightPlan ∧
      Function.Injective (relocate leftPlan rightPlan mark) ∧ Function.Surjective (relocate leftPlan rightPlan mark) := by
  obtain ⟨v,leftPlan,leftVisit,leftCount,leftLayout⟩:=heap_collect_allocation_layout left order
  obtain ⟨w,rightPlan,rightVisit,rightCount,rightLayout⟩:=heap_collect_allocation_layout right order
  have same:=visit_unique leftVisit rightVisit
  subst w
  exact ⟨v,leftPlan,rightPlan,leftCount,rightCount,leftLayout,rightLayout,
    relocate_injective leftPlan rightPlan mark,relocate_surjective leftPlan rightPlan mark⟩

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.laid_out_compact
#print axioms SectorLisp.WasmBridge.RawGcBoundary.heap_collect_allocation_layout
#print axioms SectorLisp.WasmBridge.RawGcBoundary.heap_collect_node_bijection
