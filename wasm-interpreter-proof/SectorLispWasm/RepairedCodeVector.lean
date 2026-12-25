import SectorLispWasm.RepairedImage
import SectorLispWasm.RepairedCodeCursor
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 5000000
namespace SectorLisp.WasmBridge.RepairedCodeVector
open Wasm Wasm.Binary RepairedRawCodeWindows
attribute [local cbv_opaque] RepairedRawCodeWindows.window Decoder.code
attribute [local cbv_eval] RepairedCodeCursor.byte_window RepairedCodeCursor.take_window RepairedCodeCursor.start RepairedCodeCursor.stop RepairedCodeCursor.size
attribute [local cbv_eval] RepairedRawCodeWindows.require_raw RepairedRawCodeWindows.tick_raw RepairedRawCodeWindows.ensure_raw RepairedRawCodeWindows.field_decode_raw RepairedRawCodeWindows.field_addr_raw RepairedRawCodeWindows.field_car_raw RepairedRawCodeWindows.field_cdr_raw RepairedRawCodeWindows.alloc_raw RepairedRawCodeWindows.assoc_raw RepairedRawCodeWindows.pairlis_raw RepairedRawCodeWindows.copy_raw RepairedRawCodeWindows.collect_raw RepairedRawCodeWindows.evlis_raw RepairedRawCodeWindows.evcon_raw RepairedRawCodeWindows.apply_raw RepairedRawCodeWindows.application_raw RepairedRawCodeWindows.dynamic_raw RepairedRawCodeWindows.eval_raw RepairedRawCodeWindows.emitByte_raw RepairedRawCodeWindows.emitCharacter_raw RepairedRawCodeWindows.readKey_raw RepairedRawCodeWindows.scan_raw RepairedRawCodeWindows.eqToken_raw RepairedRawCodeWindows.intern_raw RepairedRawCodeWindows.readObject_raw RepairedRawCodeWindows.readList_raw RepairedRawCodeWindows.readValue_raw RepairedRawCodeWindows.put_raw RepairedRawCodeWindows.printName_raw RepairedRawCodeWindows.printObject_raw RepairedRawCodeWindows.printList_raw RepairedRawCodeWindows.run_raw
private instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) :=
  fun x y=>match x,y with
  | .ok a,.ok b=>if h:a=b then .isTrue (congrArg Except.ok h) else .isFalse (fun e=>h (Except.ok.inj e))
  | .error a,.error b=>if h:a=b then .isTrue (congrArg Except.error h) else .isFalse (fun e=>h (Except.error.inj e))
  | .ok _,.error _=>.isFalse (by intro h;cases h)
  | .error _,.ok _=>.isFalse (by intro h;cases h)
/-- Compose the ACTUAL complete code vector from32 certified raw reader successes.
The opaque code parser is rewritten only by its proved exact-cursor equations. -/
theorem decoded : complete (vector Decoder.code) (window 440 2696)=.ok RepairedImage.codes.toArray := by decide_cbv
end SectorLisp.WasmBridge.RepairedCodeVector
#print axioms SectorLisp.WasmBridge.RepairedCodeVector.decoded
