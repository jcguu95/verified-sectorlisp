import SectorLispWasm.RepairedRawGcAddressPermutation

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader SlispCompiler.Wasm

/-- Every old/uncopied address retains its exact identity. -/
theorem relocate_outside {shape : Shape} (left right : Plan shape) (base address : Nat)
    (outside : address<base ∨ base+shape.cells≤address) : relocate left right base address=address := by
  rw [relocate,ite_eq_right (show ¬(base≤address ∧ address<base+shape.cells) by omega)]

/-- The GC permutation has an exact inverse on typed pointers as well as cells. -/
theorem relocate_pointer_inverse {shape : Shape} (left right : Plan shape) (base : Nat) (pointer : Ptr) :
    mapPtr (relocate right left base) (mapPtr (relocate left right base) pointer)=pointer := by
  cases pointer with
  | atom => rfl
  | cell => simp only [mapPtr,relocate_inverse]

/-- Distinct node occurrences retain distinct pointer identities; atoms and
    opaque old cells are not merged with any newly copied cell. -/
theorem relocate_pointer_injective {shape : Shape} (left right : Plan shape) (base : Nat) :
    Function.Injective (mapPtr (relocate left right base)) := by
  intro p q same
  have equal:=congrArg (mapPtr (relocate right left base)) same
  simpa only [relocate_pointer_inverse] using equal

/-- Typed EQ is preserved for corresponding pointer operands, including
    equal-valued but distinct freshly copied nodes. Heap operand correspondence
    and recursive evaluator transport remain separate requirements. -/
theorem relocate_eq_result {shape : Shape} (left right : Plan shape) (base : Nat) (p q : Ptr) :
    AssemblyLisp.eqResult (mapPtr (relocate left right base) p) (mapPtr (relocate left right base) q)=
      mapPtr (relocate left right base) (AssemblyLisp.eqResult p q) := by
  by_cases equal : p=q
  · subst q
    simp [AssemblyLisp.eqResult,AssemblyLisp.truth,mapPtr]
  · have distinct : mapPtr (relocate left right base) p≠mapPtr (relocate left right base) q :=
      fun same=>equal (relocate_pointer_injective left right base same)
    unfold AssemblyLisp.eqResult
    rw [ite_eq_right distinct,ite_eq_right equal]
    rfl

/-- ATOM retains its exact result under the same node permutation. -/
theorem relocate_atom_result {shape : Shape} (left right : Plan shape) (base : Nat) (pointer : Ptr) :
    AssemblyLisp.atomResult (mapPtr (relocate left right base) pointer)=
      mapPtr (relocate left right base) (AssemblyLisp.atomResult pointer) := by
  cases pointer <;> rfl

/-- Relocated typed pointers remain encodable under the finite physical word
    ceiling. Unvisited pointers outside the copied region keep their original
    encoding; no global child-liveness premise is used. -/
theorem relocate_pointer_encoded {shape : Shape} (left right : Plan shape) (base : Nat) {pointer : Ptr}
    (encoded : Encodable pointer) (words : 32768+4*(base+shape.cells)≤4294967296) :
    Encodable (mapPtr (relocate left right base) pointer) := by
  cases pointer with
  | atom symbol => exact encoded
  | cell address =>
    by_cases inside : base≤address ∧ address<base+shape.cells
    · have bound:=plan_index_bounds left base address inside.1 inside.2
      have output:=plan_address_bounds right base (left.index base address) bound
      change 32768+4*(relocate left right base address)<4294967296
      rw [relocate,ite_eq_left inside]
      omega
    · simpa only [mapPtr,relocate,ite_eq_right inside] using encoded

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.relocate_outside
#print axioms SectorLisp.WasmBridge.RawGcBoundary.relocate_pointer_inverse
#print axioms SectorLisp.WasmBridge.RawGcBoundary.relocate_pointer_injective
#print axioms SectorLisp.WasmBridge.RawGcBoundary.relocate_eq_result
#print axioms SectorLisp.WasmBridge.RawGcBoundary.relocate_atom_result
#print axioms SectorLisp.WasmBridge.RawGcBoundary.relocate_pointer_encoded
