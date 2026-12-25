import SectorLispWasm.RepairedImage
import SectorLispWasm.ScalarDecoder
import SectorLispWasm.CodeWindows
import SectorLispWasm.CodePayload
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 5000000
namespace SectorLisp.WasmBridge.RepairedRawCodeWindows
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
/-- An actual cursor in the SAME complete4603-byte module buffer. -/
def window (a z : Nat) : ByteSlice := RepairedImage.bytes.toByteSlice a z
/-- Actual raw native code success with the SAME underlying module and remaining section. -/
theorem require_raw : Decoder.code (window 441 2696)=.ok ((⟨(#[] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),GuardBody.requireBody⟩:CodeFunc),window 457 2696) := by decide_cbv
/-- Actual raw native code success with the SAME underlying module and remaining section. -/
theorem tick_raw : Decoder.code (window 457 2696)=.ok ((⟨(#[] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),GuardBody.tickBody⟩:CodeFunc),window 482 2696) := by decide_cbv
/-- Actual raw native code success with the SAME underlying module and remaining section. -/
theorem ensure_raw : Decoder.code (window 482 2696)=.ok ((⟨(#[ (2,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),EnsureBody.body⟩:CodeFunc),window 527 2696) := by decide_cbv
/-- Actual raw native code success with the SAME underlying module and remaining section. -/
theorem field_decode_raw : Decoder.code (window 527 2696)=.ok ((⟨(#[] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),FieldBody.decode⟩:CodeFunc),window 552 2696) := by decide_cbv
/-- Actual raw native code success with the SAME underlying module and remaining section. -/
theorem field_addr_raw : Decoder.code (window 552 2696)=.ok ((⟨(#[ (1,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),FieldBody.addr⟩:CodeFunc),window 640 2696) := by decide_cbv
/-- Actual raw native code success with the SAME underlying module and remaining section. -/
theorem field_car_raw : Decoder.code (window 640 2696)=.ok ((⟨(#[ (1,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),FieldBody.car⟩:CodeFunc),window 672 2696) := by decide_cbv
/-- Actual raw native code success with the SAME underlying module and remaining section. -/
theorem field_cdr_raw : Decoder.code (window 672 2696)=.ok ((⟨(#[ (1,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),FieldBody.cdr⟩:CodeFunc),window 704 2696) := by decide_cbv
/-- Actual raw native code success with the SAME underlying module and remaining section. -/
theorem alloc_raw : Decoder.code (window 704 2696)=.ok ((⟨(#[ (2, ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),AllocBody.body⟩:CodeFunc),window 776 2696) := by decide_cbv
/-- Actual raw native code success with the SAME underlying module and remaining section. -/
theorem assoc_raw : Decoder.code (window 776 2696)=.ok ((⟨(#[ (4,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),BindingBody.assoc⟩:CodeFunc),window 866 2696) := by decide_cbv
/-- Actual raw native code success with the SAME underlying module and remaining section. -/
theorem pairlis_raw : Decoder.code (window 866 2696)=.ok ((⟨(#[ (5,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),BindingBody.pairlis⟩:CodeFunc),window 960 2696) := by decide_cbv
/-- Actual raw native code success with the SAME underlying module and remaining section. -/
theorem copy_raw : Decoder.code (window 960 2696)=.ok ((⟨(#[ (5,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),CopyBody.body⟩:CodeFunc),window 1100 2696) := by decide_cbv
/-- Actual raw native code success with the SAME underlying module and remaining section. -/
theorem collect_raw : Decoder.code (window 1100 2696)=.ok ((⟨(#[ (6,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),CollectBody.body⟩:CodeFunc),window 1207 2696) := by decide_cbv
/-- Actual raw native code success with the SAME underlying module and remaining section. -/
theorem evlis_raw : Decoder.code (window 1207 2696)=.ok ((⟨(#[ (4,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),EvalBody.evlis⟩:CodeFunc),window 1265 2696) := by decide_cbv
/-- Actual raw native code success with the SAME underlying module and remaining section. -/
theorem evcon_raw : Decoder.code (window 1265 2696)=.ok ((⟨(#[ (4,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),EvconRepair.body⟩:CodeFunc),window 1345 2696) := by decide_cbv
/-- Actual raw native code success with the SAME underlying module and remaining section. -/
theorem apply_raw : Decoder.code (window 1345 2696)=.ok ((⟨(#[ (7,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),EvalCallBody.apply⟩:CodeFunc),window 1626 2696) := by decide_cbv
/-- Actual raw native code success with the SAME underlying module and remaining section. -/
theorem application_raw : Decoder.code (window 1626 2696)=.ok ((⟨(#[ (3,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),EvalCallBody.application⟩:CodeFunc),window 1663 2696) := by decide_cbv
/-- Actual raw native code success with the SAME underlying module and remaining section. -/
theorem dynamic_raw : Decoder.code (window 1663 2696)=.ok ((⟨(#[ (2,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),EvalCallBody.dynamic⟩:CodeFunc),window 1731 2696) := by decide_cbv
/-- Actual raw native code success with the SAME underlying module and remaining section. -/
theorem eval_raw : Decoder.code (window 1731 2696)=.ok ((⟨(#[ (1,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),EvalBody.eval⟩:CodeFunc),window 1811 2696) := by decide_cbv
/-- Actual raw native code success with the SAME underlying module and remaining section. -/
theorem emitByte_raw : Decoder.code (window 1811 2696)=.ok ((⟨(#[] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),IoBody.emitByte⟩:CodeFunc),window 1828 2696) := by decide_cbv
/-- Actual raw native code success with the SAME underlying module and remaining section. -/
theorem emitCharacter_raw : Decoder.code (window 1828 2696)=.ok ((⟨(#[] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),IoBody.emitCharacter⟩:CodeFunc),window 1864 2696) := by decide_cbv
/-- Actual raw native code success with the SAME underlying module and remaining section. -/
theorem readKey_raw : Decoder.code (window 1864 2696)=.ok ((⟨(#[ (1,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),IoBody.readKey⟩:CodeFunc),window 1927 2696) := by decide_cbv
/-- Actual raw native code success with the SAME underlying module and remaining section. -/
theorem scan_raw : Decoder.code (window 1927 2696)=.ok ((⟨(#[ (2,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),ScanBody.body⟩:CodeFunc),window 2035 2696) := by decide_cbv
/-- Actual raw native code success with the SAME underlying module and remaining section. -/
theorem eqToken_raw : Decoder.code (window 2035 2696)=.ok ((⟨(#[ (1,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),EqTokenBody.body⟩:CodeFunc),window 2117 2696) := by decide_cbv
/-- Actual raw native code success with the SAME underlying module and remaining section. -/
theorem intern_raw : Decoder.code (window 2117 2696)=.ok ((⟨(#[ (3,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),InternFallbackRepair.body⟩:CodeFunc),window 2343 2696) := by decide_cbv
/-- Actual raw native code success with the SAME underlying module and remaining section. -/
theorem readObject_raw : Decoder.code (window 2343 2696)=.ok ((⟨(#[] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),ReadBody.objectBody⟩:CodeFunc),window 2380 2696) := by decide_cbv
/-- Actual raw native code success with the SAME underlying module and remaining section. -/
theorem readList_raw : Decoder.code (window 2380 2696)=.ok ((⟨(#[ (3,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),ReadBody.listBody⟩:CodeFunc),window 2437 2696) := by decide_cbv
/-- Actual raw native code success with the SAME underlying module and remaining section. -/
theorem readValue_raw : Decoder.code (window 2437 2696)=.ok ((⟨(#[] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),ReadBody.valueBody⟩:CodeFunc),window 2454 2696) := by decide_cbv
/-- Actual raw native code success with the SAME underlying module and remaining section. -/
theorem put_raw : Decoder.code (window 2454 2696)=.ok ((⟨(#[] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),IoBody.put⟩:CodeFunc),window 2487 2696) := by decide_cbv
/-- Actual raw native code success with the SAME underlying module and remaining section. -/
theorem printName_raw : Decoder.code (window 2487 2696)=.ok ((⟨(#[ (1,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),PrintBody.name⟩:CodeFunc),window 2540 2696) := by decide_cbv
/-- Actual raw native code success with the SAME underlying module and remaining section. -/
theorem printObject_raw : Decoder.code (window 2540 2696)=.ok ((⟨(#[] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),PrintBody.object⟩:CodeFunc),window 2574 2696) := by decide_cbv
/-- Actual raw native code success with the SAME underlying module and remaining section. -/
theorem printList_raw : Decoder.code (window 2574 2696)=.ok ((⟨(#[ (3,ValueType.i32) ] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),PrintBody.list⟩:CodeFunc),window 2664 2696) := by decide_cbv
/-- Actual raw native code success with the SAME underlying module and remaining section. -/
theorem run_raw : Decoder.code (window 2664 2696)=.ok ((⟨(#[] : Array (Nat × ValueType)).toList.flatMap (fun (n,t)=>List.replicate n t),RunBody.body⟩:CodeFunc),window 2696 2696) := by decide_cbv
/-- Absolute function boundaries in the current repaired module. -/
def ranges : List (Nat × Nat) := [(441,457),(457,482),(482,527),(527,552),(552,640),(640,672),(672,704),(704,776),(776,866),(866,960),(960,1100),(1100,1207),(1207,1265),(1265,1345),(1345,1626),(1626,1663),(1663,1731),(1731,1811),(1811,1828),(1828,1864),(1864,1927),(1927,2035),(2035,2117),(2117,2343),(2343,2380),(2380,2437),(2437,2454),(2454,2487),(2487,2540),(2540,2574),(2574,2664),(2664,2696)]
/-- Every raw function parse is linked to the next absolute cursor in code-vector order. -/
theorem all_raw : _root_.List.Forall₂ (fun range code=>Decoder.code (window range.1 2696)=.ok (code,window range.2 2696)) ranges RepairedImage.codes := by
  unfold ranges RepairedImage.codes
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
end SectorLisp.WasmBridge.RepairedRawCodeWindows
#print axioms SectorLisp.WasmBridge.RepairedRawCodeWindows.require_raw
#print axioms SectorLisp.WasmBridge.RepairedRawCodeWindows.tick_raw
#print axioms SectorLisp.WasmBridge.RepairedRawCodeWindows.ensure_raw
#print axioms SectorLisp.WasmBridge.RepairedRawCodeWindows.field_decode_raw
#print axioms SectorLisp.WasmBridge.RepairedRawCodeWindows.field_addr_raw
#print axioms SectorLisp.WasmBridge.RepairedRawCodeWindows.field_car_raw
#print axioms SectorLisp.WasmBridge.RepairedRawCodeWindows.field_cdr_raw
#print axioms SectorLisp.WasmBridge.RepairedRawCodeWindows.alloc_raw
#print axioms SectorLisp.WasmBridge.RepairedRawCodeWindows.assoc_raw
#print axioms SectorLisp.WasmBridge.RepairedRawCodeWindows.pairlis_raw
#print axioms SectorLisp.WasmBridge.RepairedRawCodeWindows.copy_raw
#print axioms SectorLisp.WasmBridge.RepairedRawCodeWindows.collect_raw
#print axioms SectorLisp.WasmBridge.RepairedRawCodeWindows.evlis_raw
#print axioms SectorLisp.WasmBridge.RepairedRawCodeWindows.evcon_raw
#print axioms SectorLisp.WasmBridge.RepairedRawCodeWindows.apply_raw
#print axioms SectorLisp.WasmBridge.RepairedRawCodeWindows.application_raw
#print axioms SectorLisp.WasmBridge.RepairedRawCodeWindows.dynamic_raw
#print axioms SectorLisp.WasmBridge.RepairedRawCodeWindows.eval_raw
#print axioms SectorLisp.WasmBridge.RepairedRawCodeWindows.emitByte_raw
#print axioms SectorLisp.WasmBridge.RepairedRawCodeWindows.emitCharacter_raw
#print axioms SectorLisp.WasmBridge.RepairedRawCodeWindows.readKey_raw
#print axioms SectorLisp.WasmBridge.RepairedRawCodeWindows.scan_raw
#print axioms SectorLisp.WasmBridge.RepairedRawCodeWindows.eqToken_raw
#print axioms SectorLisp.WasmBridge.RepairedRawCodeWindows.intern_raw
#print axioms SectorLisp.WasmBridge.RepairedRawCodeWindows.readObject_raw
#print axioms SectorLisp.WasmBridge.RepairedRawCodeWindows.readList_raw
#print axioms SectorLisp.WasmBridge.RepairedRawCodeWindows.readValue_raw
#print axioms SectorLisp.WasmBridge.RepairedRawCodeWindows.put_raw
#print axioms SectorLisp.WasmBridge.RepairedRawCodeWindows.printName_raw
#print axioms SectorLisp.WasmBridge.RepairedRawCodeWindows.printObject_raw
#print axioms SectorLisp.WasmBridge.RepairedRawCodeWindows.printList_raw
#print axioms SectorLisp.WasmBridge.RepairedRawCodeWindows.run_raw
#print axioms SectorLisp.WasmBridge.RepairedRawCodeWindows.all_raw
