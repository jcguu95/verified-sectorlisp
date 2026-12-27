import SectorLispWasm.RepairedRawGcPointerPermutation
import SectorLispWasm.RepairedRawGcAllocationLayout

namespace SectorLisp.WasmBridge.RawGcBoundary

/-- Separate opaque old identities from canonical new node occurrences. -/
inductive Ref where
  | atom (s : Nat)
  | old (a : Nat)
  | node (index : Nat)
  deriving DecidableEq

def Ref.shift (offset : Nat) : Ref → Ref
  | .atom s => .atom s
  | .old a => .old a
  | .node index => .node (offset+index)

def Ref.Valid (mark count : Nat) : Ref → Prop
  | .atom _ => True
  | .old a => a<mark
  | .node index => index<count

def Ref.resolve {shape : Shape} (plan : Plan shape) (base : Nat) : Ref → Ptr
  | .atom s => .atom s
  | .old a => .cell a
  | .node index => .cell (plan.address base index)

def Shape.oldBounds (mark : Nat) : Shape → Prop
  | .atom _ => True
  | .old a => a<mark
  | .node v w => v.oldBounds mark ∧ w.oldBounds mark

def Shape.rootRef (offset : Nat) : Shape → Ref
  | .atom s => .atom s
  | .old a => .old a
  | .node v w => .node (offset+v.cells+w.cells)

/-- Canonical CAR/CDR references for every node occurrence, independent of
    actual mixed-order allocation addresses. The parent follows both children. -/
def Shape.nodeFields : Shape → Nat → Option (Ref × Ref)
  | .atom _,_ | .old _,_ => none
  | .node v w,index =>
    if index<v.cells then v.nodeFields index else
    if index<v.cells+w.cells then (w.nodeFields (index-v.cells)).map
      (fun pair=>(pair.1.shift v.cells,pair.2.shift v.cells)) else
    if index=v.cells+w.cells then some (v.rootRef 0,w.rootRef v.cells) else none

theorem ref_valid_mono {mark count later : Nat} {ref : Ref}
    (valid : ref.Valid mark count) (growth : count≤later) : ref.Valid mark later := by
  cases ref <;> simp only [Ref.Valid] at * <;> omega

theorem ref_shift_valid {mark count offset : Nat} {ref : Ref} (valid : ref.Valid mark count) :
    (ref.shift offset).Valid mark (offset+count) := by
  cases ref <;> simp only [Ref.shift,Ref.Valid] at * <;> omega

/-- Opaque old-reference bounds follow from the actual allocation layout. -/
theorem laid_out_old_bounds {shape : Shape} {plan : Plan shape} {mark base : Nat} {heap : Heap} {pointer : Ptr}
    (source : LaidOut mark heap base pointer plan) : shape.oldBounds mark := by
  induction source with
  | atom => trivial
  | old base a bound => exact bound
  | carFirst first second found ihHead ihTail => exact ⟨ihHead,ihTail⟩
  | cdrFirst first second found ihHead ihTail => exact ⟨ihHead,ihTail⟩

theorem root_ref_valid (shape : Shape) (mark offset : Nat) (old : shape.oldBounds mark) :
    (shape.rootRef offset).Valid mark (offset+shape.cells) := by
  cases shape <;> simp only [Shape.rootRef,Shape.cells,Shape.oldBounds,Ref.Valid] at * <;> omega

/-- Every canonical node field references an exact new occurrence or a bounded
    old opaque cell; it does not assume that the old cell can be dereferenced. -/
theorem node_fields_refs_valid {shape : Shape} {mark index : Nat} {p q : Ref}
    (old : shape.oldBounds mark) (found : shape.nodeFields index=some (p,q)) :
    p.Valid mark shape.cells ∧ q.Valid mark shape.cells := by
  induction shape generalizing index p q with
  | atom => simp [Shape.nodeFields] at found
  | old => simp [Shape.nodeFields] at found
  | node v w ihHead ihTail =>
    by_cases first : index<v.cells
    · simp only [Shape.nodeFields,ite_eq_left first] at found
      have children:=ihHead old.1 found
      exact ⟨ref_valid_mono children.1 (by simp only [Shape.cells];omega),
        ref_valid_mono children.2 (by simp only [Shape.cells];omega)⟩
    · by_cases second : index<v.cells+w.cells
      · simp only [Shape.nodeFields,ite_eq_right first,ite_eq_left second] at found
        cases cell : w.nodeFields (index-v.cells) with
        | none => simp [cell] at found
        | some pair =>
          rcases pair with ⟨u,z⟩
          have same : (u.shift v.cells,z.shift v.cells)=(p,q) := by simpa only [cell,Option.map_some,Option.some.injEq] using found
          cases same
          have children:=ihTail old.2 cell
          exact ⟨ref_valid_mono (ref_shift_valid children.1) (by simp only [Shape.cells];omega),
            ref_valid_mono (ref_shift_valid children.2) (by simp only [Shape.cells];omega)⟩
      · by_cases parent : index=v.cells+w.cells
        · simp only [Shape.nodeFields,ite_eq_right first,ite_eq_right second,ite_eq_left parent,Option.some.injEq] at found
          cases found
          exact ⟨ref_valid_mono (root_ref_valid v mark 0 old.1) (by simp only [Shape.cells];omega),
            ref_valid_mono (root_ref_valid w mark v.cells old.2) (by simp only [Shape.cells];omega)⟩
        · simp [Shape.nodeFields,first,second,parent] at found

/-- Resolve the same exact source occurrence through two actual allocation
    plans. The pointer permutation matches every valid canonical field. -/
theorem resolve_ref_relocate {shape : Shape} (left right : Plan shape) (mark base : Nat) {ref : Ref}
    (valid : ref.Valid mark shape.cells) (order : mark≤base) :
    mapPtr (relocate left right base) (ref.resolve left base)=ref.resolve right base := by
  cases ref with
  | atom => rfl
  | old a =>
    change a<mark at valid
    change Ptr.cell (relocate left right base a)=Ptr.cell a
    rw [relocate_outside left right base a (Or.inl (by omega))]
  | node index =>
    change index<shape.cells at valid
    have bound:=plan_address_bounds left base index valid
    change Ptr.cell (relocate left right base (left.address base index))=Ptr.cell (right.address base index)
    rw [relocate,ite_eq_left bound,plan_index_address left base index valid]

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.laid_out_old_bounds
#print axioms SectorLisp.WasmBridge.RawGcBoundary.root_ref_valid
#print axioms SectorLisp.WasmBridge.RawGcBoundary.node_fields_refs_valid
#print axioms SectorLisp.WasmBridge.RawGcBoundary.resolve_ref_relocate
