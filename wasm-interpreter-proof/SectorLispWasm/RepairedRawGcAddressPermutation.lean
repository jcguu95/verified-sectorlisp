import SectorLispWasm.RepairedRawMixedGcPlacement

namespace SectorLisp.WasmBridge.RawGcBoundary

/-- The actual traversal choices of each new node, indexed by the unique
    visited shape. Canonical node indices always list head, tail, then parent. -/
inductive Plan : Shape → Type where
  | atom (s) : Plan (.atom s)
  | old (a) : Plan (.old a)
  | carFirst {v w} : Plan v → Plan w → Plan (.node v w)
  | cdrFirst {v w} : Plan v → Plan w → Plan (.node v w)

/-- Canonical node occurrence to its physical allocation address. -/
def Plan.address {shape : Shape} (plan : Plan shape) (base index : Nat) : Nat :=
  match plan with
  | .atom _ | .old _ => base
  | @carFirst v w head tail =>
    if index<v.cells then head.address base index else
    if index<v.cells+w.cells then tail.address (base+v.cells) (index-v.cells) else base+v.cells+w.cells
  | @cdrFirst v w head tail =>
    if index<v.cells then head.address (base+w.cells) index else
    if index<v.cells+w.cells then tail.address base (index-v.cells) else base+v.cells+w.cells

/-- Physical allocation address to the same canonical node occurrence. -/
def Plan.index {shape : Shape} (plan : Plan shape) (base address : Nat) : Nat :=
  match plan with
  | .atom _ | .old _ => 0
  | @carFirst v w head tail =>
    if address<base+v.cells then head.index base address else
    if address<base+v.cells+w.cells then v.cells+tail.index (base+v.cells) address else v.cells+w.cells
  | @cdrFirst v w head tail =>
    if address<base+w.cells then v.cells+tail.index base address else
    if address<base+w.cells+v.cells then head.index (base+w.cells) address else v.cells+w.cells

/-- Every canonical node lands in its exact, contiguous allocation interval. -/
theorem plan_address_bounds {shape : Shape} (plan : Plan shape) (base index : Nat)
    (bound : index<shape.cells) : base≤plan.address base index ∧ plan.address base index<base+shape.cells := by
  induction plan generalizing base index with
  | atom => simp only [Shape.cells] at bound;omega
  | old => simp only [Shape.cells] at bound;omega
  | @carFirst v w head tail ihHead ihTail =>
    by_cases first : index<v.cells
    · rw [Plan.address,ite_eq_left first]
      have h:=ihHead base index first
      simp only [Shape.cells];omega
    · by_cases second : index<v.cells+w.cells
      · rw [Plan.address,ite_eq_right first,ite_eq_left second]
        have h:=ihTail (base+v.cells) (index-v.cells) (by omega)
        simp only [Shape.cells];omega
      · rw [Plan.address,ite_eq_right first,ite_eq_right second]
        simp only [Shape.cells];omega
  | @cdrFirst v w head tail ihHead ihTail =>
    by_cases first : index<v.cells
    · rw [Plan.address,ite_eq_left first]
      have h:=ihHead (base+w.cells) index first
      simp only [Shape.cells];omega
    · by_cases second : index<v.cells+w.cells
      · rw [Plan.address,ite_eq_right first,ite_eq_left second]
        have h:=ihTail base (index-v.cells) (by omega)
        simp only [Shape.cells];omega
      · rw [Plan.address,ite_eq_right first,ite_eq_right second]
        simp only [Shape.cells];omega

/-- Every address in the allocation interval has a bounded canonical index. -/
theorem plan_index_bounds {shape : Shape} (plan : Plan shape) (base address : Nat)
    (lower : base≤address) (upper : address<base+shape.cells) : plan.index base address<shape.cells := by
  induction plan generalizing base address with
  | atom => simp only [Shape.cells] at upper;omega
  | old => simp only [Shape.cells] at upper;omega
  | @carFirst v w head tail ihHead ihTail =>
    by_cases first : address<base+v.cells
    · rw [Plan.index,ite_eq_left first]
      have h:=ihHead base address lower first
      simp only [Shape.cells];omega
    · by_cases second : address<base+v.cells+w.cells
      · rw [Plan.index,ite_eq_right first,ite_eq_left second]
        have h:=ihTail (base+v.cells) address (by omega) (by omega)
        simp only [Shape.cells];omega
      · rw [Plan.index,ite_eq_right first,ite_eq_right second]
        simp only [Shape.cells];omega
  | @cdrFirst v w head tail ihHead ihTail =>
    by_cases first : address<base+w.cells
    · rw [Plan.index,ite_eq_left first]
      have h:=ihTail base address lower first
      simp only [Shape.cells];omega
    · by_cases second : address<base+w.cells+v.cells
      · rw [Plan.index,ite_eq_right first,ite_eq_left second]
        have h:=ihHead (base+w.cells) address (by omega) (by omega)
        simp only [Shape.cells];omega
      · rw [Plan.index,ite_eq_right first,ite_eq_right second]
        simp only [Shape.cells];omega

/-- Canonical-to-physical-to-canonical round-trip; node occurrences are never
    identified merely because they have equal tree contents. -/
theorem plan_index_address {shape : Shape} (plan : Plan shape) (base index : Nat)
    (bound : index<shape.cells) : plan.index base (plan.address base index)=index := by
  induction plan generalizing base index with
  | atom => simp only [Shape.cells] at bound;omega
  | old => simp only [Shape.cells] at bound;omega
  | @carFirst v w head tail ihHead ihTail =>
    by_cases first : index<v.cells
    · have h:=plan_address_bounds head base index first
      rw [Plan.address,ite_eq_left first,Plan.index,ite_eq_left h.2]
      exact ihHead base index first
    · by_cases second : index<v.cells+w.cells
      · have h:=plan_address_bounds tail (base+v.cells) (index-v.cells) (by omega)
        rw [Plan.address,ite_eq_right first,ite_eq_left second,Plan.index,
          ite_eq_right (show ¬tail.address (base+v.cells) (index-v.cells)<base+v.cells by omega),
          ite_eq_left (show tail.address (base+v.cells) (index-v.cells)<base+v.cells+w.cells by omega),
          ihTail _ _ (by omega)]
        omega
      · have last : index=v.cells+w.cells := by simp only [Shape.cells] at bound;omega
        rw [Plan.address,ite_eq_right first,ite_eq_right second,Plan.index,
          ite_eq_right (show ¬base+v.cells+w.cells<base+v.cells by omega),ite_eq_right (Nat.lt_irrefl _)]
        exact last.symm
  | @cdrFirst v w head tail ihHead ihTail =>
    by_cases first : index<v.cells
    · have h:=plan_address_bounds head (base+w.cells) index first
      rw [Plan.address,ite_eq_left first,Plan.index,
        ite_eq_right (show ¬head.address (base+w.cells) index<base+w.cells by omega),
        ite_eq_left (show head.address (base+w.cells) index<base+w.cells+v.cells by omega)]
      exact ihHead _ _ first
    · by_cases second : index<v.cells+w.cells
      · have h:=plan_address_bounds tail base (index-v.cells) (by omega)
        rw [Plan.address,ite_eq_right first,ite_eq_left second,Plan.index,ite_eq_left h.2,ihTail _ _ (by omega)]
        omega
      · have last : index=v.cells+w.cells := by simp only [Shape.cells] at bound;omega
        rw [Plan.address,ite_eq_right first,ite_eq_right second,Plan.index,
          ite_eq_right (show ¬base+v.cells+w.cells<base+w.cells by omega),
          ite_eq_right (show ¬base+v.cells+w.cells<base+w.cells+v.cells by omega)]
        exact last.symm

/-- Physical-to-canonical-to-physical round-trip, covering every allocated node. -/
theorem plan_address_index {shape : Shape} (plan : Plan shape) (base address : Nat)
    (lower : base≤address) (upper : address<base+shape.cells) :
    plan.address base (plan.index base address)=address := by
  induction plan generalizing base address with
  | atom => simp only [Shape.cells] at upper;omega
  | old => simp only [Shape.cells] at upper;omega
  | @carFirst v w head tail ihHead ihTail =>
    by_cases first : address<base+v.cells
    · have h:=plan_index_bounds head base address lower first
      rw [Plan.index,ite_eq_left first,Plan.address,ite_eq_left h]
      exact ihHead _ _ lower first
    · by_cases second : address<base+v.cells+w.cells
      · have h:=plan_index_bounds tail (base+v.cells) address (by omega) (by omega)
        rw [Plan.index,ite_eq_right first,ite_eq_left second,Plan.address,
          ite_eq_right (show ¬v.cells+tail.index (base+v.cells) address<v.cells by omega),
          ite_eq_left (show v.cells+tail.index (base+v.cells) address<v.cells+w.cells by omega)]
        simp only [Nat.add_sub_cancel_left]
        exact ihTail _ _ (by omega) (by omega)
      · rw [Plan.index,ite_eq_right first,ite_eq_right second,Plan.address,
          ite_eq_right (show ¬v.cells+w.cells<v.cells by omega),ite_eq_right (Nat.lt_irrefl _)]
        simp only [Shape.cells] at upper;omega
  | @cdrFirst v w head tail ihHead ihTail =>
    by_cases first : address<base+w.cells
    · have h:=plan_index_bounds tail base address lower first
      rw [Plan.index,ite_eq_left first,Plan.address,
        ite_eq_right (show ¬v.cells+tail.index base address<v.cells by omega),
        ite_eq_left (show v.cells+tail.index base address<v.cells+w.cells by omega)]
      simp only [Nat.add_sub_cancel_left]
      exact ihTail _ _ lower first
    · by_cases second : address<base+w.cells+v.cells
      · have h:=plan_index_bounds head (base+w.cells) address (by omega) (by omega)
        rw [Plan.index,ite_eq_right first,ite_eq_left second,Plan.address,ite_eq_left h]
        exact ihHead _ _ (by omega) (by omega)
      · rw [Plan.index,ite_eq_right first,ite_eq_right second,Plan.address,
          ite_eq_right (show ¬v.cells+w.cells<v.cells by omega),ite_eq_right (Nat.lt_irrefl _)]
        simp only [Shape.cells] at upper;omega

/-- Permute new node addresses by their exact occurrence; all addresses outside
    the copied region retain identity, including opaque old pointers. -/
def relocate {shape : Shape} (left right : Plan shape) (base address : Nat) : Nat :=
  if base≤address ∧ address<base+shape.cells then right.address base (left.index base address) else address

/-- The address permutation has an explicit inverse over every Nat address. -/
theorem relocate_inverse {shape : Shape} (left right : Plan shape) (base address : Nat) :
    relocate right left base (relocate left right base address)=address := by
  by_cases inside : base≤address ∧ address<base+shape.cells
  · have indexBound:=plan_index_bounds left base address inside.1 inside.2
    have output:=plan_address_bounds right base (left.index base address) indexBound
    have inner : relocate left right base address=right.address base (left.index base address) := by rw [relocate,ite_eq_left inside]
    rw [inner,relocate,ite_eq_left output,plan_index_address right _ _ indexBound]
    exact plan_address_index left _ _ inside.1 inside.2
  · have inner : relocate left right base address=address := by rw [relocate,ite_eq_right inside]
    rw [inner,relocate,ite_eq_right inside]

/-- Equal relocated addresses imply equal original node identities. -/
theorem relocate_injective {shape : Shape} (left right : Plan shape) (base : Nat) :
    Function.Injective (relocate left right base) := by
  intro a b same
  have equal:=congrArg (relocate right left base) same
  simpa only [relocate_inverse] using equal

/-- Every target address has an original preimage, including the old region. -/
theorem relocate_surjective {shape : Shape} (left right : Plan shape) (base : Nat) :
    Function.Surjective (relocate left right base) := by
  intro address
  exact ⟨relocate right left base address,relocate_inverse right left base address⟩

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.plan_address_bounds
#print axioms SectorLisp.WasmBridge.RawGcBoundary.plan_index_bounds
#print axioms SectorLisp.WasmBridge.RawGcBoundary.plan_index_address
#print axioms SectorLisp.WasmBridge.RawGcBoundary.plan_address_index
#print axioms SectorLisp.WasmBridge.RawGcBoundary.relocate_inverse
#print axioms SectorLisp.WasmBridge.RawGcBoundary.relocate_injective
#print axioms SectorLisp.WasmBridge.RawGcBoundary.relocate_surjective
