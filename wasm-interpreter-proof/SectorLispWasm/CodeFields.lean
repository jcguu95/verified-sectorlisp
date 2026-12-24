import SectorLispWasm.RunBody
import SectorLispWasm.ModuleFields
namespace SectorLisp.WasmBridge.CodeFields
open Wasm
/-- The32 exact function bodies already covered by individual decoding proofs.
This connects their named code to the full candidate AST; it is not whole decoding. -/
def codes : List CodeFunc := [
  ⟨(#[] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),GuardBody.requireBody⟩,
  ⟨(#[] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),GuardBody.tickBody⟩,
  ⟨(#[ (2,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),EnsureBody.body⟩,
  ⟨(#[] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),FieldBody.decode⟩,
  ⟨(#[ (1,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),FieldBody.addr⟩,
  ⟨(#[ (1,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),FieldBody.car⟩,
  ⟨(#[ (1,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),FieldBody.cdr⟩,
  ⟨(#[ (2, ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),AllocBody.body⟩,
  ⟨(#[ (4,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),BindingBody.assoc⟩,
  ⟨(#[ (5,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),BindingBody.pairlis⟩,
  ⟨(#[ (5,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),CopyBody.body⟩,
  ⟨(#[ (6,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),CollectBody.body⟩,
  ⟨(#[ (4,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),EvalBody.evlis⟩,
  ⟨(#[ (4,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),EvconRepair.body⟩,
  ⟨(#[ (7,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),EvalCallBody.apply⟩,
  ⟨(#[ (3,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),EvalCallBody.application⟩,
  ⟨(#[ (2,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),EvalCallBody.dynamic⟩,
  ⟨(#[ (1,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),EvalBody.eval⟩,
  ⟨(#[] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),IoBody.emitByte⟩,
  ⟨(#[] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),IoBody.emitCharacter⟩,
  ⟨(#[ (1,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),IoBody.readKey⟩,
  ⟨(#[ (2,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),ScanBody.body⟩,
  ⟨(#[ (1,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),EqTokenBody.body⟩,
  ⟨(#[ (3,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),InternBody.body⟩,
  ⟨(#[] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),ReadBody.objectBody⟩,
  ⟨(#[ (3,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),ReadBody.listBody⟩,
  ⟨(#[] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),ReadBody.valueBody⟩,
  ⟨(#[] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),IoBody.put⟩,
  ⟨(#[ (1,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),PrintBody.name⟩,
  ⟨(#[] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),PrintBody.object⟩,
  ⟨(#[ (3,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),PrintBody.list⟩,
  ⟨(#[] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),RunBody.body⟩]
/-- ALL candidate function bodies and locals equal the independently proved named code. -/
theorem module_code : ModuleImage.module.funcs.map (fun f=> (⟨f.locals,f.body⟩ : CodeFunc))=codes := by rfl
/-- Pairing exact function type indices with that same code recovers ALL native functions. -/
theorem module_functions : List.zipWith (fun t c=> (⟨.typeidx t,c.locals,c.expr⟩ : ModuleFunc)) ModuleFields.functionTypes codes=ModuleImage.module.funcs := by rfl
end SectorLisp.WasmBridge.CodeFields
#print axioms SectorLisp.WasmBridge.CodeFields.module_code
#print axioms SectorLisp.WasmBridge.CodeFields.module_functions
