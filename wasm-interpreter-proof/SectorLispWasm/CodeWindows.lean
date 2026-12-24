import SectorLispWasm.CodeFields
namespace SectorLisp.WasmBridge.CodeWindows
open Wasm
/-- All32 current function windows, in the actual code-vector order. -/
def ranges : List (Nat × Nat) := [(441,457),(457,482),(482,527),(527,552),(552,640),(640,672),(672,704),(704,776),(776,866),(866,960),(960,1100),(1100,1207),(1207,1265),(1265,1345),(1345,1626),(1626,1663),(1663,1731),(1731,1811),(1811,1828),(1828,1864),(1864,1927),(1927,2035),(2035,2117),(2117,2344),(2344,2381),(2381,2438),(2438,2455),(2455,2488),(2488,2541),(2541,2575),(2575,2665),(2665,2697)]

/-- Actual Decoder.code success on the exact current function window. -/
theorem require_decoded : Wasm.Binary.complete Decoder.code (EvconRepairBinary.bytes.extract 441 457).toByteSlice=.ok (⟨(#[] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),GuardBody.requireBody⟩ : CodeFunc) := by
  have h := Binary.require_decoded
  rw [Binary.require_slice] at h
  rw [EvconRepairBinary.require_slice]
  exact ParserComposition.code_body _ _ _ h

/-- Actual Decoder.code success on the exact current function window. -/
theorem tick_decoded : Wasm.Binary.complete Decoder.code (EvconRepairBinary.bytes.extract 457 482).toByteSlice=.ok (⟨(#[] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),GuardBody.tickBody⟩ : CodeFunc) := by
  have h := Binary.tick_decoded
  rw [Binary.tick_slice] at h
  rw [EvconRepairBinary.tick_slice]
  exact ParserComposition.code_body _ _ _ h

/-- Actual Decoder.code success on the exact current function window. -/
theorem ensure_decoded : Wasm.Binary.complete Decoder.code (EvconRepairBinary.bytes.extract 482 527).toByteSlice=.ok (⟨(#[ (2,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),EnsureBody.body⟩ : CodeFunc) := by
  have h := Binary.ensure_decoded
  rw [Binary.ensure_slice] at h
  rw [EvconRepairBinary.ensure_slice]
  exact ParserComposition.code_body _ _ _ h

/-- Actual Decoder.code success on the exact current function window. -/
theorem field_decode_decoded : Wasm.Binary.complete Decoder.code (EvconRepairBinary.bytes.extract 527 552).toByteSlice=.ok (⟨(#[] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),FieldBody.decode⟩ : CodeFunc) := by
  have h := Binary.field_decode_decoded
  rw [Binary.field_decode_slice] at h
  rw [EvconRepairBinary.field_decode_slice]
  exact ParserComposition.code_body _ _ _ h

/-- Actual Decoder.code success on the exact current function window. -/
theorem field_addr_decoded : Wasm.Binary.complete Decoder.code (EvconRepairBinary.bytes.extract 552 640).toByteSlice=.ok (⟨(#[ (1,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),FieldBody.addr⟩ : CodeFunc) := by
  have h := Binary.field_addr_decoded
  rw [Binary.field_addr_slice] at h
  rw [EvconRepairBinary.field_addr_slice]
  exact ParserComposition.code_body _ _ _ h

/-- Actual Decoder.code success on the exact current function window. -/
theorem field_car_decoded : Wasm.Binary.complete Decoder.code (EvconRepairBinary.bytes.extract 640 672).toByteSlice=.ok (⟨(#[ (1,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),FieldBody.car⟩ : CodeFunc) := by
  have h := Binary.field_car_decoded
  rw [Binary.field_car_slice] at h
  rw [EvconRepairBinary.field_car_slice]
  exact ParserComposition.code_body _ _ _ h

/-- Actual Decoder.code success on the exact current function window. -/
theorem field_cdr_decoded : Wasm.Binary.complete Decoder.code (EvconRepairBinary.bytes.extract 672 704).toByteSlice=.ok (⟨(#[ (1,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),FieldBody.cdr⟩ : CodeFunc) := by
  have h := Binary.field_cdr_decoded
  rw [Binary.field_cdr_slice] at h
  rw [EvconRepairBinary.field_cdr_slice]
  exact ParserComposition.code_body _ _ _ h

/-- Actual Decoder.code success on the exact current function window. -/
theorem alloc_decoded : Wasm.Binary.complete Decoder.code (EvconRepairBinary.bytes.extract 704 776).toByteSlice=.ok (⟨(#[ (2, ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),AllocBody.body⟩ : CodeFunc) := by
  have h := Binary.alloc_decoded
  rw [Binary.alloc_slice] at h
  rw [EvconRepairBinary.alloc_slice]
  exact ParserComposition.code_body _ _ _ h

/-- Actual Decoder.code success on the exact current function window. -/
theorem assoc_decoded : Wasm.Binary.complete Decoder.code (EvconRepairBinary.bytes.extract 776 866).toByteSlice=.ok (⟨(#[ (4,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),BindingBody.assoc⟩ : CodeFunc) := by
  have h := Binary.assoc_decoded
  rw [Binary.assoc_slice] at h
  rw [EvconRepairBinary.assoc_slice]
  exact ParserComposition.code_body _ _ _ h

/-- Actual Decoder.code success on the exact current function window. -/
theorem pairlis_decoded : Wasm.Binary.complete Decoder.code (EvconRepairBinary.bytes.extract 866 960).toByteSlice=.ok (⟨(#[ (5,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),BindingBody.pairlis⟩ : CodeFunc) := by
  have h := Binary.pairlis_decoded
  rw [Binary.pairlis_slice] at h
  rw [EvconRepairBinary.pairlis_slice]
  exact ParserComposition.code_body _ _ _ h

/-- Actual Decoder.code success on the exact current function window. -/
theorem copy_decoded : Wasm.Binary.complete Decoder.code (EvconRepairBinary.bytes.extract 960 1100).toByteSlice=.ok (⟨(#[ (5,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),CopyBody.body⟩ : CodeFunc) := by
  have h := Binary.copy_decoded
  rw [Binary.copy_slice] at h
  rw [EvconRepairBinary.copy_slice]
  exact ParserComposition.code_body _ _ _ h

/-- Actual Decoder.code success on the exact current function window. -/
theorem collect_decoded : Wasm.Binary.complete Decoder.code (EvconRepairBinary.bytes.extract 1100 1207).toByteSlice=.ok (⟨(#[ (6,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),CollectBody.body⟩ : CodeFunc) := by
  have h := Binary.collect_decoded
  rw [Binary.collect_slice] at h
  rw [EvconRepairBinary.collect_slice]
  exact ParserComposition.code_body _ _ _ h

/-- Actual Decoder.code success on the exact current function window. -/
theorem evlis_decoded : Wasm.Binary.complete Decoder.code (EvconRepairBinary.bytes.extract 1207 1265).toByteSlice=.ok (⟨(#[ (4,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),EvalBody.evlis⟩ : CodeFunc) := by
  have h := Binary.evlis_decoded
  rw [Binary.evlis_slice] at h
  rw [EvconRepairBinary.evlis_slice]
  exact ParserComposition.code_body _ _ _ h

/-- Actual Decoder.code success on the exact current function window. -/
theorem evcon_decoded : Wasm.Binary.complete Decoder.code (EvconRepairBinary.bytes.extract 1265 1345).toByteSlice=.ok (⟨(#[ (4,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),EvconRepair.body⟩ : CodeFunc) := by
  rw [EvconRepairBinary.evcon_slice]
  exact ParserComposition.code_body _ _ _ EvconRepair.body_decoded

/-- Actual Decoder.code success on the exact current function window. -/
theorem apply_decoded : Wasm.Binary.complete Decoder.code (EvconRepairBinary.bytes.extract 1345 1626).toByteSlice=.ok (⟨(#[ (7,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),EvalCallBody.apply⟩ : CodeFunc) := by
  have h := Binary.apply_binary_decoded
  rw [Binary.apply_slice] at h
  rw [EvconRepairBinary.apply_slice]
  exact ParserComposition.code_body _ _ _ h

/-- Actual Decoder.code success on the exact current function window. -/
theorem application_decoded : Wasm.Binary.complete Decoder.code (EvconRepairBinary.bytes.extract 1626 1663).toByteSlice=.ok (⟨(#[ (3,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),EvalCallBody.application⟩ : CodeFunc) := by
  have h := Binary.application_binary_decoded
  rw [Binary.application_slice] at h
  rw [EvconRepairBinary.application_slice]
  exact ParserComposition.code_body _ _ _ h

/-- Actual Decoder.code success on the exact current function window. -/
theorem dynamic_decoded : Wasm.Binary.complete Decoder.code (EvconRepairBinary.bytes.extract 1663 1731).toByteSlice=.ok (⟨(#[ (2,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),EvalCallBody.dynamic⟩ : CodeFunc) := by
  have h := Binary.dynamic_binary_decoded
  rw [Binary.dynamic_slice] at h
  rw [EvconRepairBinary.dynamic_slice]
  exact ParserComposition.code_body _ _ _ h

/-- Actual Decoder.code success on the exact current function window. -/
theorem eval_decoded : Wasm.Binary.complete Decoder.code (EvconRepairBinary.bytes.extract 1731 1811).toByteSlice=.ok (⟨(#[ (1,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),EvalBody.eval⟩ : CodeFunc) := by
  have h := Binary.eval_decoded
  rw [Binary.eval_slice] at h
  rw [EvconRepairBinary.eval_slice]
  exact ParserComposition.code_body _ _ _ h

/-- Actual Decoder.code success on the exact current function window. -/
theorem emitByte_decoded : Wasm.Binary.complete Decoder.code (EvconRepairBinary.bytes.extract 1811 1828).toByteSlice=.ok (⟨(#[] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),IoBody.emitByte⟩ : CodeFunc) := by
  have h := Binary.emitByte_decoded
  rw [Binary.emitByte_slice] at h
  rw [EvconRepairBinary.emitByte_slice]
  exact ParserComposition.code_body _ _ _ h

/-- Actual Decoder.code success on the exact current function window. -/
theorem emitCharacter_decoded : Wasm.Binary.complete Decoder.code (EvconRepairBinary.bytes.extract 1828 1864).toByteSlice=.ok (⟨(#[] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),IoBody.emitCharacter⟩ : CodeFunc) := by
  have h := Binary.emitCharacter_decoded
  rw [Binary.emitCharacter_slice] at h
  rw [EvconRepairBinary.emitCharacter_slice]
  exact ParserComposition.code_body _ _ _ h

/-- Actual Decoder.code success on the exact current function window. -/
theorem readKey_decoded : Wasm.Binary.complete Decoder.code (EvconRepairBinary.bytes.extract 1864 1927).toByteSlice=.ok (⟨(#[ (1,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),IoBody.readKey⟩ : CodeFunc) := by
  have h := Binary.readKey_decoded
  rw [Binary.readKey_slice] at h
  rw [EvconRepairBinary.readKey_slice]
  exact ParserComposition.code_body _ _ _ h

/-- Actual Decoder.code success on the exact current function window. -/
theorem scan_decoded : Wasm.Binary.complete Decoder.code (EvconRepairBinary.bytes.extract 1927 2035).toByteSlice=.ok (⟨(#[ (2,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),ScanBody.body⟩ : CodeFunc) := by
  have h := Binary.scan_decoded
  rw [Binary.scan_slice] at h
  rw [EvconRepairBinary.scan_slice]
  exact ParserComposition.code_body _ _ _ h

/-- Actual Decoder.code success on the exact current function window. -/
theorem eqToken_decoded : Wasm.Binary.complete Decoder.code (EvconRepairBinary.bytes.extract 2035 2117).toByteSlice=.ok (⟨(#[ (1,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),EqTokenBody.body⟩ : CodeFunc) := by
  have h := Binary.eqToken_decoded
  rw [Binary.eqToken_slice] at h
  rw [EvconRepairBinary.eqToken_slice]
  exact ParserComposition.code_body _ _ _ h

/-- Actual Decoder.code success on the exact current function window. -/
theorem intern_decoded : Wasm.Binary.complete Decoder.code (EvconRepairBinary.bytes.extract 2117 2344).toByteSlice=.ok (⟨(#[ (3,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),InternBody.body⟩ : CodeFunc) := by
  have h := Binary.intern_decoded
  rw [Binary.intern_slice] at h
  rw [EvconRepairBinary.intern_slice]
  exact ParserComposition.code_body _ _ _ h

/-- Actual Decoder.code success on the exact current function window. -/
theorem readObject_decoded : Wasm.Binary.complete Decoder.code (EvconRepairBinary.bytes.extract 2344 2381).toByteSlice=.ok (⟨(#[] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),ReadBody.objectBody⟩ : CodeFunc) := by
  have h := Binary.readObject_decoded
  rw [Binary.readObject_slice] at h
  rw [EvconRepairBinary.readObject_slice]
  exact ParserComposition.code_body _ _ _ h

/-- Actual Decoder.code success on the exact current function window. -/
theorem readList_decoded : Wasm.Binary.complete Decoder.code (EvconRepairBinary.bytes.extract 2381 2438).toByteSlice=.ok (⟨(#[ (3,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),ReadBody.listBody⟩ : CodeFunc) := by
  have h := Binary.readList_decoded
  rw [Binary.readList_slice] at h
  rw [EvconRepairBinary.readList_slice]
  exact ParserComposition.code_body _ _ _ h

/-- Actual Decoder.code success on the exact current function window. -/
theorem readValue_decoded : Wasm.Binary.complete Decoder.code (EvconRepairBinary.bytes.extract 2438 2455).toByteSlice=.ok (⟨(#[] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),ReadBody.valueBody⟩ : CodeFunc) := by
  have h := Binary.readValue_decoded
  rw [Binary.readValue_slice] at h
  rw [EvconRepairBinary.readValue_slice]
  exact ParserComposition.code_body _ _ _ h

/-- Actual Decoder.code success on the exact current function window. -/
theorem put_decoded : Wasm.Binary.complete Decoder.code (EvconRepairBinary.bytes.extract 2455 2488).toByteSlice=.ok (⟨(#[] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),IoBody.put⟩ : CodeFunc) := by
  have h := Binary.put_decoded
  rw [Binary.put_slice] at h
  rw [EvconRepairBinary.put_slice]
  exact ParserComposition.code_body _ _ _ h

/-- Actual Decoder.code success on the exact current function window. -/
theorem printName_decoded : Wasm.Binary.complete Decoder.code (EvconRepairBinary.bytes.extract 2488 2541).toByteSlice=.ok (⟨(#[ (1,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),PrintBody.name⟩ : CodeFunc) := by
  have h := Binary.printName_decoded
  rw [Binary.printName_slice] at h
  rw [EvconRepairBinary.printName_slice]
  exact ParserComposition.code_body _ _ _ h

/-- Actual Decoder.code success on the exact current function window. -/
theorem printObject_decoded : Wasm.Binary.complete Decoder.code (EvconRepairBinary.bytes.extract 2541 2575).toByteSlice=.ok (⟨(#[] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),PrintBody.object⟩ : CodeFunc) := by
  have h := Binary.printObject_decoded
  rw [Binary.printObject_slice] at h
  rw [EvconRepairBinary.printObject_slice]
  exact ParserComposition.code_body _ _ _ h

/-- Actual Decoder.code success on the exact current function window. -/
theorem printList_decoded : Wasm.Binary.complete Decoder.code (EvconRepairBinary.bytes.extract 2575 2665).toByteSlice=.ok (⟨(#[ (3,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),PrintBody.list⟩ : CodeFunc) := by
  have h := Binary.printList_decoded
  rw [Binary.printList_slice] at h
  rw [EvconRepairBinary.printList_slice]
  exact ParserComposition.code_body _ _ _ h

/-- Actual Decoder.code success on the exact current function window. -/
theorem run_decoded : Wasm.Binary.complete Decoder.code (EvconRepairBinary.bytes.extract 2665 2697).toByteSlice=.ok (⟨(#[] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),RunBody.body⟩ : CodeFunc) := by
  rw [RunBody.current_slice]
  exact RunBody.code_decoded

/-- Every current range decodes to the corresponding independently named function.
This complete list certificate does not yet compose global cursors/code-vector framing. -/
theorem all_decoded : _root_.List.Forall₂ (fun range code=> Wasm.Binary.complete Decoder.code (EvconRepairBinary.bytes.extract range.1 range.2).toByteSlice=.ok code) ranges CodeFields.codes := by
  unfold ranges CodeFields.codes
  constructor
  · exact require_decoded
  constructor
  · exact tick_decoded
  constructor
  · exact ensure_decoded
  constructor
  · exact field_decode_decoded
  constructor
  · exact field_addr_decoded
  constructor
  · exact field_car_decoded
  constructor
  · exact field_cdr_decoded
  constructor
  · exact alloc_decoded
  constructor
  · exact assoc_decoded
  constructor
  · exact pairlis_decoded
  constructor
  · exact copy_decoded
  constructor
  · exact collect_decoded
  constructor
  · exact evlis_decoded
  constructor
  · exact evcon_decoded
  constructor
  · exact apply_decoded
  constructor
  · exact application_decoded
  constructor
  · exact dynamic_decoded
  constructor
  · exact eval_decoded
  constructor
  · exact emitByte_decoded
  constructor
  · exact emitCharacter_decoded
  constructor
  · exact readKey_decoded
  constructor
  · exact scan_decoded
  constructor
  · exact eqToken_decoded
  constructor
  · exact intern_decoded
  constructor
  · exact readObject_decoded
  constructor
  · exact readList_decoded
  constructor
  · exact readValue_decoded
  constructor
  · exact put_decoded
  constructor
  · exact printName_decoded
  constructor
  · exact printObject_decoded
  constructor
  · exact printList_decoded
  constructor
  · exact run_decoded
  exact _root_.List.Forall₂.nil
end SectorLisp.WasmBridge.CodeWindows
#print axioms SectorLisp.WasmBridge.CodeWindows.require_decoded
#print axioms SectorLisp.WasmBridge.CodeWindows.tick_decoded
#print axioms SectorLisp.WasmBridge.CodeWindows.ensure_decoded
#print axioms SectorLisp.WasmBridge.CodeWindows.field_decode_decoded
#print axioms SectorLisp.WasmBridge.CodeWindows.field_addr_decoded
#print axioms SectorLisp.WasmBridge.CodeWindows.field_car_decoded
#print axioms SectorLisp.WasmBridge.CodeWindows.field_cdr_decoded
#print axioms SectorLisp.WasmBridge.CodeWindows.alloc_decoded
#print axioms SectorLisp.WasmBridge.CodeWindows.assoc_decoded
#print axioms SectorLisp.WasmBridge.CodeWindows.pairlis_decoded
#print axioms SectorLisp.WasmBridge.CodeWindows.copy_decoded
#print axioms SectorLisp.WasmBridge.CodeWindows.collect_decoded
#print axioms SectorLisp.WasmBridge.CodeWindows.evlis_decoded
#print axioms SectorLisp.WasmBridge.CodeWindows.evcon_decoded
#print axioms SectorLisp.WasmBridge.CodeWindows.apply_decoded
#print axioms SectorLisp.WasmBridge.CodeWindows.application_decoded
#print axioms SectorLisp.WasmBridge.CodeWindows.dynamic_decoded
#print axioms SectorLisp.WasmBridge.CodeWindows.eval_decoded
#print axioms SectorLisp.WasmBridge.CodeWindows.emitByte_decoded
#print axioms SectorLisp.WasmBridge.CodeWindows.emitCharacter_decoded
#print axioms SectorLisp.WasmBridge.CodeWindows.readKey_decoded
#print axioms SectorLisp.WasmBridge.CodeWindows.scan_decoded
#print axioms SectorLisp.WasmBridge.CodeWindows.eqToken_decoded
#print axioms SectorLisp.WasmBridge.CodeWindows.intern_decoded
#print axioms SectorLisp.WasmBridge.CodeWindows.readObject_decoded
#print axioms SectorLisp.WasmBridge.CodeWindows.readList_decoded
#print axioms SectorLisp.WasmBridge.CodeWindows.readValue_decoded
#print axioms SectorLisp.WasmBridge.CodeWindows.put_decoded
#print axioms SectorLisp.WasmBridge.CodeWindows.printName_decoded
#print axioms SectorLisp.WasmBridge.CodeWindows.printObject_decoded
#print axioms SectorLisp.WasmBridge.CodeWindows.printList_decoded
#print axioms SectorLisp.WasmBridge.CodeWindows.run_decoded
#print axioms SectorLisp.WasmBridge.CodeWindows.all_decoded
