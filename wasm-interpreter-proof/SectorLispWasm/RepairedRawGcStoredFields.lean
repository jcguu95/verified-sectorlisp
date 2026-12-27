import SectorLispWasm.RepairedRawGcCanonicalFields

namespace SectorLisp.WasmBridge.RawGcBoundary

def Plan.head {v w : Shape} : Plan (.node v w) → Plan v
  | .carFirst head _ | .cdrFirst head _ => head

def Plan.tail {v w : Shape} : Plan (.node v w) → Plan w
  | .carFirst _ tail | .cdrFirst _ tail => tail

def Plan.headBase {v w : Shape} (base : Nat) : Plan (.node v w) → Nat
  | .carFirst _ _ => base
  | .cdrFirst _ _ => base+w.cells

def Plan.tailBase {v w : Shape} (base : Nat) : Plan (.node v w) → Nat
  | .carFirst _ _ => base+v.cells
  | .cdrFirst _ _ => base

/-- Root references are the same occurrence under any canonical offset. -/
theorem root_ref_shift (shape : Shape) (offset : Nat) :
    shape.rootRef offset=(shape.rootRef 0).shift offset := by
  cases shape <;> simp [Shape.rootRef,Ref.shift,Nat.add_assoc]

/-- Resolve head-subtree fields through the entire allocation plan. -/
theorem resolve_head_ref {v w : Shape} (plan : Plan (.node v w)) (mark base : Nat) {ref : Ref}
    (valid : ref.Valid mark v.cells) :
    ref.resolve plan base=ref.resolve plan.head (plan.headBase base) := by
  cases plan <;> cases ref <;>
    simp only [Ref.resolve,Ref.Valid,Plan.address,Plan.head,Plan.headBase] at *
  all_goals rw [ite_eq_left valid]

/-- Resolve tail-subtree fields through the exact canonical occurrence offset. -/
theorem resolve_tail_ref {v w : Shape} (plan : Plan (.node v w)) (mark base : Nat) {ref : Ref}
    (valid : ref.Valid mark w.cells) :
    (ref.shift v.cells).resolve plan base=ref.resolve plan.tail (plan.tailBase base) := by
  cases plan <;> cases ref <;>
    simp only [Ref.shift,Ref.resolve,Ref.Valid,Plan.address,Plan.tail,Plan.tailBase] at *
  all_goals rw [ite_eq_right (show ¬v.cells+_ <v.cells by omega),
    ite_eq_left (show v.cells+_ <v.cells+w.cells by omega),Nat.add_sub_cancel_left]

/-- The root reference resolves to the actual heap-layout root pointer. -/
theorem laid_out_root_reference {shape : Shape} {plan : Plan shape} {mark base : Nat}
    {heap : Heap} {pointer : Ptr} (source : LaidOut mark heap base pointer plan) :
    (shape.rootRef 0).resolve plan base=pointer := by
  cases source with
  | atom => rfl
  | old => rfl
  | @carFirst v w base p q head tail first second found =>
    simp only [Shape.rootRef,Ref.resolve,Nat.zero_add,Plan.address,
      ite_eq_right (show ¬v.cells+w.cells<v.cells by omega),ite_eq_right (Nat.lt_irrefl _)]
  | @cdrFirst v w base p q head tail first second found =>
    simp only [Shape.rootRef,Ref.resolve,Nat.zero_add,Plan.address,
      ite_eq_right (show ¬v.cells+w.cells<v.cells by omega),ite_eq_right (Nat.lt_irrefl _)]

/-- Every canonical node reference is stored in the actual heap at the exact
    occurrence address supplied by its traversal plan. This derives CAR/CDR
    fields from the allocation layout, rather than presuming matching heaps. -/
theorem laid_out_node_fields {shape : Shape} {plan : Plan shape} {mark base : Nat}
    {heap : Heap} {pointer : Ptr} (source : LaidOut mark heap base pointer plan) :
    ∀ index p q, shape.nodeFields index=some (p,q) →
      heap (plan.address base index)=some (p.resolve plan base,q.resolve plan base) := by
  induction source with
  | atom => intro index p q found;simp [Shape.nodeFields] at found
  | old => intro index p q found;simp [Shape.nodeFields] at found
  | @carFirst v w base p q head tail first second found ihHead ihTail =>
    intro index u z canonical
    by_cases inHead : index<v.cells
    · simp only [Shape.nodeFields,ite_eq_left inHead] at canonical
      have fields:=node_fields_refs_valid (laid_out_old_bounds first) canonical
      rw [Plan.address,ite_eq_left inHead]
      have actual:=ihHead index u z canonical
      simpa only [resolve_head_ref (.carFirst head tail) mark base fields.1,
        resolve_head_ref (.carFirst head tail) mark base fields.2,Plan.head,Plan.headBase] using actual
    · by_cases inTail : index<v.cells+w.cells
      · simp only [Shape.nodeFields,ite_eq_right inHead,ite_eq_left inTail] at canonical
        cases cell : w.nodeFields (index-v.cells) with
        | none => simp [cell] at canonical
        | some pair =>
          rcases pair with ⟨a,b⟩
          have same : (a.shift v.cells,b.shift v.cells)=(u,z) := by simpa only [cell,Option.map_some,Option.some.injEq] using canonical
          cases same
          have fields:=node_fields_refs_valid (laid_out_old_bounds second) cell
          rw [Plan.address,ite_eq_right inHead,ite_eq_left inTail]
          have actual:=ihTail (index-v.cells) a b cell
          simpa only [resolve_tail_ref (.carFirst head tail) mark base fields.1,
            resolve_tail_ref (.carFirst head tail) mark base fields.2,Plan.tail,Plan.tailBase] using actual
      · by_cases parent : index=v.cells+w.cells
        · simp only [Shape.nodeFields,ite_eq_right inHead,ite_eq_right inTail,ite_eq_left parent,Option.some.injEq] at canonical
          cases canonical
          rw [Plan.address,ite_eq_right inHead,ite_eq_right inTail]
          have headValid:=root_ref_valid v mark 0 (laid_out_old_bounds first)
          have tailValid:=root_ref_valid w mark 0 (laid_out_old_bounds second)
          simp only [Nat.zero_add] at headValid tailValid
          rw [resolve_head_ref (.carFirst head tail) mark base headValid,root_ref_shift w v.cells,
            resolve_tail_ref (.carFirst head tail) mark base tailValid]
          simpa only [Plan.head,Plan.headBase,Plan.tail,Plan.tailBase,laid_out_root_reference first,laid_out_root_reference second] using found
        · simp [Shape.nodeFields,inHead,inTail,parent] at canonical
  | @cdrFirst v w base p q head tail first second found ihHead ihTail =>
    intro index u z canonical
    by_cases inHead : index<v.cells
    · simp only [Shape.nodeFields,ite_eq_left inHead] at canonical
      have fields:=node_fields_refs_valid (laid_out_old_bounds first) canonical
      rw [Plan.address,ite_eq_left inHead]
      have actual:=ihHead index u z canonical
      simpa only [resolve_head_ref (.cdrFirst head tail) mark base fields.1,
        resolve_head_ref (.cdrFirst head tail) mark base fields.2,Plan.head,Plan.headBase] using actual
    · by_cases inTail : index<v.cells+w.cells
      · simp only [Shape.nodeFields,ite_eq_right inHead,ite_eq_left inTail] at canonical
        cases cell : w.nodeFields (index-v.cells) with
        | none => simp [cell] at canonical
        | some pair =>
          rcases pair with ⟨a,b⟩
          have same : (a.shift v.cells,b.shift v.cells)=(u,z) := by simpa only [cell,Option.map_some,Option.some.injEq] using canonical
          cases same
          have fields:=node_fields_refs_valid (laid_out_old_bounds second) cell
          rw [Plan.address,ite_eq_right inHead,ite_eq_left inTail]
          have actual:=ihTail (index-v.cells) a b cell
          simpa only [resolve_tail_ref (.cdrFirst head tail) mark base fields.1,
            resolve_tail_ref (.cdrFirst head tail) mark base fields.2,Plan.tail,Plan.tailBase] using actual
      · by_cases parent : index=v.cells+w.cells
        · simp only [Shape.nodeFields,ite_eq_right inHead,ite_eq_right inTail,ite_eq_left parent,Option.some.injEq] at canonical
          cases canonical
          rw [Plan.address,ite_eq_right inHead,ite_eq_right inTail]
          have headValid:=root_ref_valid v mark 0 (laid_out_old_bounds first)
          have tailValid:=root_ref_valid w mark 0 (laid_out_old_bounds second)
          simp only [Nat.zero_add] at headValid tailValid
          rw [resolve_head_ref (.cdrFirst head tail) mark base headValid,root_ref_shift w v.cells,
            resolve_tail_ref (.cdrFirst head tail) mark base tailValid]
          simpa only [Plan.head,Plan.headBase,Plan.tail,Plan.tailBase,laid_out_root_reference first,laid_out_root_reference second] using found
        · simp [Shape.nodeFields,inHead,inTail,parent] at canonical

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.root_ref_shift
#print axioms SectorLisp.WasmBridge.RawGcBoundary.resolve_head_ref
#print axioms SectorLisp.WasmBridge.RawGcBoundary.resolve_tail_ref
#print axioms SectorLisp.WasmBridge.RawGcBoundary.laid_out_root_reference
#print axioms SectorLisp.WasmBridge.RawGcBoundary.laid_out_node_fields
