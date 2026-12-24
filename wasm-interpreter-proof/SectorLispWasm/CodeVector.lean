import SectorLispWasm.CodeCursor
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 5000000
namespace SectorLisp.WasmBridge.CodeVector
open Wasm Wasm.Binary RawCodeWindows
attribute [local cbv_opaque] RawCodeWindows.window Decoder.code
attribute [local cbv_eval] CodeCursor.byte_window CodeCursor.take_window CodeCursor.start CodeCursor.stop CodeCursor.size
attribute [local cbv_eval] RawCodeWindows.require_raw RawCodeWindows.tick_raw RawCodeWindows.ensure_raw RawCodeWindows.field_decode_raw RawCodeWindows.field_addr_raw RawCodeWindows.field_car_raw RawCodeWindows.field_cdr_raw RawCodeWindows.alloc_raw RawCodeWindows.assoc_raw RawCodeWindows.pairlis_raw RawCodeWindows.copy_raw RawCodeWindows.collect_raw RawCodeWindows.evlis_raw RawCodeWindows.evcon_raw RawCodeWindows.apply_raw RawCodeWindows.application_raw RawCodeWindows.dynamic_raw RawCodeWindows.eval_raw RawCodeWindows.emitByte_raw RawCodeWindows.emitCharacter_raw RawCodeWindows.readKey_raw RawCodeWindows.scan_raw RawCodeWindows.eqToken_raw RawCodeWindows.intern_raw RawCodeWindows.readObject_raw RawCodeWindows.readList_raw RawCodeWindows.readValue_raw RawCodeWindows.put_raw RawCodeWindows.printName_raw RawCodeWindows.printObject_raw RawCodeWindows.printList_raw RawCodeWindows.run_raw
private instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) :=
  fun x y=>match x,y with
  | .ok a,.ok b=>if h:a=b then .isTrue (congrArg Except.ok h) else .isFalse (fun e=>h (Except.ok.inj e))
  | .error a,.error b=>if h:a=b then .isTrue (congrArg Except.error h) else .isFalse (fun e=>h (Except.error.inj e))
  | .ok _,.error _=>.isFalse (by intro h;cases h)
  | .error _,.ok _=>.isFalse (by intro h;cases h)
/-- Compose the ACTUAL complete code vector from32 certified raw reader successes.
The opaque code parser is rewritten only by its proved exact-cursor equations. -/
theorem decoded : complete (vector Decoder.code) (window 440 2697)=.ok CodeFields.codes.toArray := by decide_cbv
end SectorLisp.WasmBridge.CodeVector
#print axioms SectorLisp.WasmBridge.CodeVector.decoded
