import SectorLispWasm.RepairedRawGcStoredFields

namespace SectorLisp.WasmBridge.RawGcBoundary

/-- Every canonical node occurrence supplies CAR/CDR references. -/
theorem node_fields_total (shape : Shape) (index : Nat) (bound : index<shape.cells) :
    ∃ p q, shape.nodeFields index=some (p,q) := by
  induction shape generalizing index with
  | atom => simp only [Shape.cells] at bound;omega
  | old => simp only [Shape.cells] at bound;omega
  | node v w ihHead ihTail =>
    by_cases first : index<v.cells
    · obtain ⟨p,q,found⟩:=ihHead index first
      exact ⟨p,q,by simp only [Shape.nodeFields,ite_eq_left first,found]⟩
    · by_cases second : index<v.cells+w.cells
      · obtain ⟨p,q,found⟩:=ihTail (index-v.cells) (by omega)
        exact ⟨p.shift v.cells,q.shift v.cells,by simp only [Shape.nodeFields,ite_eq_right first,ite_eq_left second,found,Option.map_some]⟩
      · have parent : index=v.cells+w.cells := by simp only [Shape.cells] at bound;omega
        exact ⟨v.rootRef 0,w.rootRef v.cells,by simp only [Shape.nodeFields,ite_eq_right first,ite_eq_right second,ite_eq_left parent]⟩

/-- Every actual new-region fetch returns corresponding CAR/CDR pointers in
    the other allocation layout. Exact operand correspondence is derived from
    canonical fields and the node-address bijection; it is not a heap premise. -/
theorem laid_out_new_region_fetch {shape : Shape} {left right : Plan shape} {mark base address : Nat}
    {leftHeap rightHeap : Heap} {leftRoot rightRoot p q : Ptr}
    (source : LaidOut mark leftHeap base leftRoot left)
    (target : LaidOut mark rightHeap base rightRoot right)
    (order : mark≤base) (lower : base≤address) (upper : address<base+shape.cells)
    (found : leftHeap address=some (p,q)) :
    rightHeap (relocate left right base address)=
      some (mapPtr (relocate left right base) p,mapPtr (relocate left right base) q) := by
  have bound:=plan_index_bounds left base address lower upper
  obtain ⟨u,z,canonical⟩:=node_fields_total shape (left.index base address) bound
  have actual:=laid_out_node_fields source _ _ _ canonical
  rw [plan_address_index left base address lower upper] at actual
  have same : (p,q)=(u.resolve left base,z.resolve left base) := Option.some.inj (found.symm.trans actual)
  have pEq:=congrArg Prod.fst same
  have qEq:=congrArg Prod.snd same
  change p=u.resolve left base at pEq
  change q=z.resolve left base at qEq
  have inside : base≤address ∧ address<base+shape.cells := ⟨lower,upper⟩
  obtain ⟨pValid,qValid⟩:=node_fields_refs_valid (laid_out_old_bounds source) canonical
  rw [pEq,qEq,resolve_ref_relocate left right mark base pValid order,
    resolve_ref_relocate left right mark base qValid order,relocate,ite_eq_left (show base≤address ∧ address<base+shape.cells from ⟨lower,upper⟩)]
  exact laid_out_node_fields target _ _ _ canonical

/-- New-region field correspondence is two-sided and preserves typed pointer
    identities. Old heap fields, raw atomic fields and recursive evaluator
    transport remain separate obligations. -/
theorem laid_out_new_region_fetch_iff {shape : Shape} {left right : Plan shape} {mark base address : Nat}
    {leftHeap rightHeap : Heap} {leftRoot rightRoot p q : Ptr}
    (source : LaidOut mark leftHeap base leftRoot left)
    (target : LaidOut mark rightHeap base rightRoot right)
    (order : mark≤base) (lower : base≤address) (upper : address<base+shape.cells) :
    leftHeap address=some (p,q) ↔ rightHeap (relocate left right base address)=
      some (mapPtr (relocate left right base) p,mapPtr (relocate left right base) q) := by
  constructor
  · exact laid_out_new_region_fetch source target order lower upper
  · intro found
    have indexBound:=plan_index_bounds left base address lower upper
    have bounds:=plan_address_bounds right base (left.index base address) indexBound
    have newBounds : base≤relocate left right base address ∧
        relocate left right base address<base+shape.cells := by
      simpa only [relocate,ite_eq_left (show base≤address ∧ address<base+shape.cells from ⟨lower,upper⟩)] using bounds
    have original:=laid_out_new_region_fetch target source order newBounds.1 newBounds.2 found
    simpa only [relocate_inverse,relocate_pointer_inverse] using original

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.node_fields_total
#print axioms SectorLisp.WasmBridge.RawGcBoundary.laid_out_new_region_fetch
#print axioms SectorLisp.WasmBridge.RawGcBoundary.laid_out_new_region_fetch_iff
