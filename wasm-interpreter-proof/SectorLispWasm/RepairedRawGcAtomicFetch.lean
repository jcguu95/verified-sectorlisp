import SectorLispWasm.RepairedRawGcHeapCorrespondence

namespace SectorLisp.WasmBridge.RawGcBoundary

/-- GC does not rewrite atomic fields or treat them as extra roots. This duty
    is about their decoded pointers, not their width or heap allocation. -/
def AtomicFieldsOld (mark : Nat) (st : AssemblyLisp.EvalState) : Prop :=
  ∀ symbol p q, st.atomicFields symbol=some (p,q) → OldPtr mark p ∧ OldPtr mark q

/-- An unchanged atomic field pair transports exactly when both decoded
    pointers are fixed by the permutation. In particular, raw word agreement
    alone does not establish this typed fetch condition. -/
theorem atomic_fetch_fixed_iff {shape : Shape} (left right : Plan shape) (mark : Nat)
    {st : AssemblyLisp.EvalState} {symbol : Nat} {p q : Ptr}
    (found : st.atomicFields symbol=some (p,q)) :
    st.atomicFields symbol=some (mapPtr (relocate left right mark) p,
      mapPtr (relocate left right mark) q) ↔
      mapPtr (relocate left right mark) p=p ∧ mapPtr (relocate left right mark) q=q := by
  rw [found,Option.some.injEq,Prod.mk.injEq]
  constructor
  · intro same
    exact ⟨same.1.symm,same.2.symm⟩
  · intro same
    exact ⟨same.1.symm,same.2.symm⟩

/-- Extend the actual mixed-order heap bijection to every source fetch,
    including atom/NIL arguments and cell-valued atomic fields. The atomic
    old-pointer duty is explicit; it is not inferred from unsigned halfwords.
    No target fetch, machine run or equality of allocation orders is assumed. -/
theorem heap_collect_closed_fetch_bijection {src leftHeap rightHeap : Heap}
    {mark base leftNext rightNext : Nat} {pointer leftRoot rightRoot : Ptr}
    (left : C.HeapCollect mark src base pointer leftHeap leftNext leftRoot)
    (right : C.HeapCollect mark src base pointer rightHeap rightNext rightRoot)
    (order : mark≤base) (closed : OldClosed src mark)
    (st : AssemblyLisp.EvalState) (atomic : AtomicFieldsOld mark st) :
    ∃ shape, ∃ leftPlan rightPlan : Plan shape,
      leftNext=mark+shape.cells ∧ rightNext=mark+shape.cells ∧
      LaidOut mark leftHeap mark leftRoot leftPlan ∧
      LaidOut mark rightHeap mark rightRoot rightPlan ∧
      (∀ (argument p q : Ptr),
        AssemblyLisp.fetch (AssemblyLisp.collect st leftHeap leftNext) argument=some (p,q) ↔
        AssemblyLisp.fetch (AssemblyLisp.collect st rightHeap rightNext)
          (mapPtr (relocate leftPlan rightPlan mark) argument)=
          some (mapPtr (relocate leftPlan rightPlan mark) p,
            mapPtr (relocate leftPlan rightPlan mark) q)) := by
  obtain ⟨shape,leftPlan,rightPlan,leftCount,rightCount,leftLayout,rightLayout,fields⟩ :=
    heap_collect_closed_field_bijection left right order closed
  refine ⟨shape,leftPlan,rightPlan,leftCount,rightCount,leftLayout,rightLayout,?_⟩
  intro argument p q
  cases argument with
  | cell address => exact fields address p q
  | atom symbol =>
    change st.atomicFields symbol=some (p,q) ↔
      st.atomicFields symbol=some (mapPtr (relocate leftPlan rightPlan mark) p,
        mapPtr (relocate leftPlan rightPlan mark) q)
    constructor
    · intro found
      obtain ⟨head,tail⟩ := atomic symbol p q found
      rw [relocate_old_pointer leftPlan rightPlan mark head,
        relocate_old_pointer leftPlan rightPlan mark tail]
      exact found
    · intro found
      obtain ⟨head,tail⟩ := atomic symbol _ _ found
      have headFixed := relocate_old_pointer rightPlan leftPlan mark head
      have tailFixed := relocate_old_pointer rightPlan leftPlan mark tail
      rw [relocate_pointer_inverse] at headFixed tailFixed
      rw [←headFixed,←tailFixed] at found
      exact found

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.atomic_fetch_fixed_iff
#print axioms SectorLisp.WasmBridge.RawGcBoundary.heap_collect_closed_fetch_bijection
