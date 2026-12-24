import SectorLispWasm.ScalarDecoder
import SectorLispWasm.CodeWindows
import SectorLispWasm.CodePayload
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 5000000
namespace SectorLisp.WasmBridge.RawCodeWindows
open Wasm Wasm.Binary
attribute [local cbv_eval] ScalarDecoder.leaf_const ScalarDecoder.leaf_eqz ScalarDecoder.leaf_eq ScalarDecoder.leaf_ne ScalarDecoder.leaf_lt_u ScalarDecoder.leaf_gt_u ScalarDecoder.leaf_le_u ScalarDecoder.leaf_ge_s ScalarDecoder.leaf_ge_u ScalarDecoder.leaf_add ScalarDecoder.leaf_sub ScalarDecoder.leaf_mul ScalarDecoder.leaf_and ScalarDecoder.leaf_or ScalarDecoder.leaf_shl ScalarDecoder.leaf_shr_u
private instance : DecidableEq ByteSlice := fun a b=>
  decidable_of_iff (ParserWindows.key a=ParserWindows.key b) (ParserWindows.eq_iff_key a b).symm
private instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) :=
  fun x y=>match x,y with
  | .ok a,.ok b=>if h:a=b then .isTrue (congrArg Except.ok h) else .isFalse (fun e=>h (Except.ok.inj e))
  | .error a,.error b=>if h:a=b then .isTrue (congrArg Except.error h) else .isFalse (fun e=>h (Except.error.inj e))
  | .ok _,.error _=>.isFalse (by intro h;cases h)
  | .error _,.ok _=>.isFalse (by intro h;cases h)
/-- An actual cursor in the SAME complete4604-byte module buffer. -/
def window (a z : Nat) : ByteSlice := ModuleImage.bytes.toByteSlice a z
/-- Actual raw native code success with the SAME underlying module and remaining section. -/
theorem require_raw : Decoder.code (window 441 2697)=.ok ((⟨(#[] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),GuardBody.requireBody⟩:CodeFunc),window 457 2697) := by decide_cbv
/-- Actual raw native code success with the SAME underlying module and remaining section. -/
theorem tick_raw : Decoder.code (window 457 2697)=.ok ((⟨(#[] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),GuardBody.tickBody⟩:CodeFunc),window 482 2697) := by decide_cbv
/-- Actual raw native code success with the SAME underlying module and remaining section. -/
theorem ensure_raw : Decoder.code (window 482 2697)=.ok ((⟨(#[ (2,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),EnsureBody.body⟩:CodeFunc),window 527 2697) := by decide_cbv
/-- Actual raw native code success with the SAME underlying module and remaining section. -/
theorem field_decode_raw : Decoder.code (window 527 2697)=.ok ((⟨(#[] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),FieldBody.decode⟩:CodeFunc),window 552 2697) := by decide_cbv
/-- Actual raw native code success with the SAME underlying module and remaining section. -/
theorem field_addr_raw : Decoder.code (window 552 2697)=.ok ((⟨(#[ (1,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),FieldBody.addr⟩:CodeFunc),window 640 2697) := by decide_cbv
/-- Actual raw native code success with the SAME underlying module and remaining section. -/
theorem field_car_raw : Decoder.code (window 640 2697)=.ok ((⟨(#[ (1,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),FieldBody.car⟩:CodeFunc),window 672 2697) := by decide_cbv
/-- Actual raw native code success with the SAME underlying module and remaining section. -/
theorem field_cdr_raw : Decoder.code (window 672 2697)=.ok ((⟨(#[ (1,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),FieldBody.cdr⟩:CodeFunc),window 704 2697) := by decide_cbv
/-- Actual raw native code success with the SAME underlying module and remaining section. -/
theorem alloc_raw : Decoder.code (window 704 2697)=.ok ((⟨(#[ (2, ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),AllocBody.body⟩:CodeFunc),window 776 2697) := by decide_cbv
/-- Actual raw native code success with the SAME underlying module and remaining section. -/
theorem assoc_raw : Decoder.code (window 776 2697)=.ok ((⟨(#[ (4,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),BindingBody.assoc⟩:CodeFunc),window 866 2697) := by decide_cbv
/-- Actual raw native code success with the SAME underlying module and remaining section. -/
theorem pairlis_raw : Decoder.code (window 866 2697)=.ok ((⟨(#[ (5,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),BindingBody.pairlis⟩:CodeFunc),window 960 2697) := by decide_cbv
/-- Actual raw native code success with the SAME underlying module and remaining section. -/
theorem copy_raw : Decoder.code (window 960 2697)=.ok ((⟨(#[ (5,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),CopyBody.body⟩:CodeFunc),window 1100 2697) := by decide_cbv
/-- Actual raw native code success with the SAME underlying module and remaining section. -/
theorem collect_raw : Decoder.code (window 1100 2697)=.ok ((⟨(#[ (6,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),CollectBody.body⟩:CodeFunc),window 1207 2697) := by decide_cbv
/-- Actual raw native code success with the SAME underlying module and remaining section. -/
theorem evlis_raw : Decoder.code (window 1207 2697)=.ok ((⟨(#[ (4,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),EvalBody.evlis⟩:CodeFunc),window 1265 2697) := by decide_cbv
/-- Actual raw native code success with the SAME underlying module and remaining section. -/
theorem evcon_raw : Decoder.code (window 1265 2697)=.ok ((⟨(#[ (4,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),EvconRepair.body⟩:CodeFunc),window 1345 2697) := by decide_cbv
/-- Actual raw native code success with the SAME underlying module and remaining section. -/
theorem apply_raw : Decoder.code (window 1345 2697)=.ok ((⟨(#[ (7,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),EvalCallBody.apply⟩:CodeFunc),window 1626 2697) := by decide_cbv
/-- Actual raw native code success with the SAME underlying module and remaining section. -/
theorem application_raw : Decoder.code (window 1626 2697)=.ok ((⟨(#[ (3,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),EvalCallBody.application⟩:CodeFunc),window 1663 2697) := by decide_cbv
/-- Actual raw native code success with the SAME underlying module and remaining section. -/
theorem dynamic_raw : Decoder.code (window 1663 2697)=.ok ((⟨(#[ (2,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),EvalCallBody.dynamic⟩:CodeFunc),window 1731 2697) := by decide_cbv
/-- Actual raw native code success with the SAME underlying module and remaining section. -/
theorem eval_raw : Decoder.code (window 1731 2697)=.ok ((⟨(#[ (1,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),EvalBody.eval⟩:CodeFunc),window 1811 2697) := by decide_cbv
/-- Actual raw native code success with the SAME underlying module and remaining section. -/
theorem emitByte_raw : Decoder.code (window 1811 2697)=.ok ((⟨(#[] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),IoBody.emitByte⟩:CodeFunc),window 1828 2697) := by decide_cbv
/-- Actual raw native code success with the SAME underlying module and remaining section. -/
theorem emitCharacter_raw : Decoder.code (window 1828 2697)=.ok ((⟨(#[] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),IoBody.emitCharacter⟩:CodeFunc),window 1864 2697) := by decide_cbv
/-- Actual raw native code success with the SAME underlying module and remaining section. -/
theorem readKey_raw : Decoder.code (window 1864 2697)=.ok ((⟨(#[ (1,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),IoBody.readKey⟩:CodeFunc),window 1927 2697) := by decide_cbv
/-- Actual raw native code success with the SAME underlying module and remaining section. -/
theorem scan_raw : Decoder.code (window 1927 2697)=.ok ((⟨(#[ (2,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),ScanBody.body⟩:CodeFunc),window 2035 2697) := by decide_cbv
/-- Actual raw native code success with the SAME underlying module and remaining section. -/
theorem eqToken_raw : Decoder.code (window 2035 2697)=.ok ((⟨(#[ (1,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),EqTokenBody.body⟩:CodeFunc),window 2117 2697) := by decide_cbv
/-- Actual raw native code success with the SAME underlying module and remaining section. -/
theorem intern_raw : Decoder.code (window 2117 2697)=.ok ((⟨(#[ (3,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),InternBody.body⟩:CodeFunc),window 2344 2697) := by decide_cbv
/-- Actual raw native code success with the SAME underlying module and remaining section. -/
theorem readObject_raw : Decoder.code (window 2344 2697)=.ok ((⟨(#[] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),ReadBody.objectBody⟩:CodeFunc),window 2381 2697) := by decide_cbv
/-- Actual raw native code success with the SAME underlying module and remaining section. -/
theorem readList_raw : Decoder.code (window 2381 2697)=.ok ((⟨(#[ (3,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),ReadBody.listBody⟩:CodeFunc),window 2438 2697) := by decide_cbv
/-- Actual raw native code success with the SAME underlying module and remaining section. -/
theorem readValue_raw : Decoder.code (window 2438 2697)=.ok ((⟨(#[] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),ReadBody.valueBody⟩:CodeFunc),window 2455 2697) := by decide_cbv
/-- Actual raw native code success with the SAME underlying module and remaining section. -/
theorem put_raw : Decoder.code (window 2455 2697)=.ok ((⟨(#[] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),IoBody.put⟩:CodeFunc),window 2488 2697) := by decide_cbv
/-- Actual raw native code success with the SAME underlying module and remaining section. -/
theorem printName_raw : Decoder.code (window 2488 2697)=.ok ((⟨(#[ (1,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),PrintBody.name⟩:CodeFunc),window 2541 2697) := by decide_cbv
/-- Actual raw native code success with the SAME underlying module and remaining section. -/
theorem printObject_raw : Decoder.code (window 2541 2697)=.ok ((⟨(#[] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),PrintBody.object⟩:CodeFunc),window 2575 2697) := by decide_cbv
/-- Actual raw native code success with the SAME underlying module and remaining section. -/
theorem printList_raw : Decoder.code (window 2575 2697)=.ok ((⟨(#[ (3,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),PrintBody.list⟩:CodeFunc),window 2665 2697) := by decide_cbv
/-- Actual raw native code success with the SAME underlying module and remaining section. -/
theorem run_raw : Decoder.code (window 2665 2697)=.ok ((⟨(#[] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),RunBody.body⟩:CodeFunc),window 2697 2697) := by decide_cbv
/-- Every raw function parse is linked to the next absolute cursor in code-vector order. -/
theorem all_raw : _root_.List.Forall₂ (fun range code=>Decoder.code (window range.1 2697)=.ok (code,window range.2 2697)) CodeWindows.ranges CodeFields.codes := by
  unfold CodeWindows.ranges CodeFields.codes
  constructor
  · exact require_raw
  constructor
  · exact tick_raw
  constructor
  · exact ensure_raw
  constructor
  · exact field_decode_raw
  constructor
  · exact field_addr_raw
  constructor
  · exact field_car_raw
  constructor
  · exact field_cdr_raw
  constructor
  · exact alloc_raw
  constructor
  · exact assoc_raw
  constructor
  · exact pairlis_raw
  constructor
  · exact copy_raw
  constructor
  · exact collect_raw
  constructor
  · exact evlis_raw
  constructor
  · exact evcon_raw
  constructor
  · exact apply_raw
  constructor
  · exact application_raw
  constructor
  · exact dynamic_raw
  constructor
  · exact eval_raw
  constructor
  · exact emitByte_raw
  constructor
  · exact emitCharacter_raw
  constructor
  · exact readKey_raw
  constructor
  · exact scan_raw
  constructor
  · exact eqToken_raw
  constructor
  · exact intern_raw
  constructor
  · exact readObject_raw
  constructor
  · exact readList_raw
  constructor
  · exact readValue_raw
  constructor
  · exact put_raw
  constructor
  · exact printName_raw
  constructor
  · exact printObject_raw
  constructor
  · exact printList_raw
  constructor
  · exact run_raw
  exact _root_.List.Forall₂.nil
end SectorLisp.WasmBridge.RawCodeWindows
#print axioms SectorLisp.WasmBridge.RawCodeWindows.require_raw
#print axioms SectorLisp.WasmBridge.RawCodeWindows.tick_raw
#print axioms SectorLisp.WasmBridge.RawCodeWindows.ensure_raw
#print axioms SectorLisp.WasmBridge.RawCodeWindows.field_decode_raw
#print axioms SectorLisp.WasmBridge.RawCodeWindows.field_addr_raw
#print axioms SectorLisp.WasmBridge.RawCodeWindows.field_car_raw
#print axioms SectorLisp.WasmBridge.RawCodeWindows.field_cdr_raw
#print axioms SectorLisp.WasmBridge.RawCodeWindows.alloc_raw
#print axioms SectorLisp.WasmBridge.RawCodeWindows.assoc_raw
#print axioms SectorLisp.WasmBridge.RawCodeWindows.pairlis_raw
#print axioms SectorLisp.WasmBridge.RawCodeWindows.copy_raw
#print axioms SectorLisp.WasmBridge.RawCodeWindows.collect_raw
#print axioms SectorLisp.WasmBridge.RawCodeWindows.evlis_raw
#print axioms SectorLisp.WasmBridge.RawCodeWindows.evcon_raw
#print axioms SectorLisp.WasmBridge.RawCodeWindows.apply_raw
#print axioms SectorLisp.WasmBridge.RawCodeWindows.application_raw
#print axioms SectorLisp.WasmBridge.RawCodeWindows.dynamic_raw
#print axioms SectorLisp.WasmBridge.RawCodeWindows.eval_raw
#print axioms SectorLisp.WasmBridge.RawCodeWindows.emitByte_raw
#print axioms SectorLisp.WasmBridge.RawCodeWindows.emitCharacter_raw
#print axioms SectorLisp.WasmBridge.RawCodeWindows.readKey_raw
#print axioms SectorLisp.WasmBridge.RawCodeWindows.scan_raw
#print axioms SectorLisp.WasmBridge.RawCodeWindows.eqToken_raw
#print axioms SectorLisp.WasmBridge.RawCodeWindows.intern_raw
#print axioms SectorLisp.WasmBridge.RawCodeWindows.readObject_raw
#print axioms SectorLisp.WasmBridge.RawCodeWindows.readList_raw
#print axioms SectorLisp.WasmBridge.RawCodeWindows.readValue_raw
#print axioms SectorLisp.WasmBridge.RawCodeWindows.put_raw
#print axioms SectorLisp.WasmBridge.RawCodeWindows.printName_raw
#print axioms SectorLisp.WasmBridge.RawCodeWindows.printObject_raw
#print axioms SectorLisp.WasmBridge.RawCodeWindows.printList_raw
#print axioms SectorLisp.WasmBridge.RawCodeWindows.run_raw
#print axioms SectorLisp.WasmBridge.RawCodeWindows.all_raw
