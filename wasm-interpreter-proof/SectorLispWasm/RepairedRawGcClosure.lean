import SectorLispWasm.RepairedRawGcHeapCorrespondence
import SectorLisp.AssemblyReadInvariant

namespace SectorLisp.WasmBridge.RawGcBoundary

/-- Original finite READ establishes every old-prefix closure from its input
    heap validity. Raw atomic fields need no liveness assumption here: READ
    allocates the actual list children and does not collect atomic fields. -/
theorem read_heap_closed {context : AssemblyReader.ReaderContext}
    {st out : AssemblyReader.ReaderState} {pointer : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyReader.Read context st out pointer events)
    (valid : Lisp.Valid st.eval.data) (mark : Nat) : OldClosed out.eval.data.heap mark := by
  have final := (AssemblyReader.read_heap_invariant source valid).1
  exact heapOrdered_oldClosed final.ordered mark

/-- Valid canonical references resolve below the compacted frontier. Old
    references remain opaque; no dereference or represented tree is required. -/
theorem resolved_ref_old {shape : Shape} (plan : Plan shape) (mark : Nat) {ref : Ref}
    (valid : ref.Valid mark shape.cells) :
    OldPtr (mark+shape.cells) (ref.resolve plan mark) := by
  cases ref with
  | atom => trivial
  | old address => change address<mark at valid;change address<mark+shape.cells;omega
  | node index => exact (plan_address_bounds plan mark index valid).2

/-- The entire compacted heap is closed from the source old-prefix closure
    and the actual allocation layout. New fields are derived from canonical
    node occurrences, not re-assumed as live children of the output heap. -/
theorem laid_out_closed {src heap : Heap} {mark : Nat} {root : Ptr}
    {shape : Shape} {plan : Plan shape}
    (layout : LaidOut mark heap mark root plan)
    (agree : OldAgree src heap mark) (closed : OldClosed src mark) :
    OldClosed heap (mark+shape.cells) := by
  intro address p q upper found
  by_cases old : address<mark
  · have original : src address=some (p,q) := (agree address old).symm.trans found
    obtain ⟨head,tail⟩ := closed address p q old original
    exact ⟨oldPtr_mono (by omega) head,oldPtr_mono (by omega) tail⟩
  · have lower : mark≤address := by omega
    have bound := plan_index_bounds plan mark address lower upper
    obtain ⟨u,z,canonical⟩ := node_fields_total shape (plan.index mark address) bound
    have actual := laid_out_node_fields layout _ _ _ canonical
    rw [plan_address_index plan mark address lower upper] at actual
    have same : (p,q)=(u.resolve plan mark,z.resolve plan mark) :=
      Option.some.inj (found.symm.trans actual)
    cases same
    obtain ⟨head,tail⟩ := node_fields_refs_valid (laid_out_old_bounds layout) canonical
    exact ⟨resolved_ref_old plan mark head,resolved_ref_old plan mark tail⟩

/-- Each genuine original mixed-order GC establishes closure at its own new
    frontier, independently of copy order and without global source liveness.
    This discharges the output closure duty for subsequent GC boundaries; the
    source prefix's closure and recursive preservation still need their proofs. -/
theorem heap_collect_closed {src heap : Heap} {mark base next : Nat} {pointer root : Ptr}
    (source : C.HeapCollect mark src base pointer heap next root)
    (order : mark≤base) (closed : OldClosed src mark) : OldClosed heap next := by
  obtain ⟨shape,plan,visited,count,layout⟩ := heap_collect_allocation_layout source order
  rw [count]
  exact laid_out_closed layout (heap_collect_old_agree source order) closed

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.read_heap_closed
#print axioms SectorLisp.WasmBridge.RawGcBoundary.resolved_ref_old
#print axioms SectorLisp.WasmBridge.RawGcBoundary.laid_out_closed
#print axioms SectorLisp.WasmBridge.RawGcBoundary.heap_collect_closed
