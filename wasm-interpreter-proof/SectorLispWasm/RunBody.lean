import SectorLispWasm.ParserComposition
import SectorLispWasm.ByteProvenance
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace SectorLisp.WasmBridge.RunBody
open Wasm
/-- The actual32-byte native36 wrapper, previously outside the31 function windows. -/
def bytes : ByteArray := ⟨#[31,0,65,128,128,4,65,8,35,5,35,0,75,4,127,35,5,5,35,0,11,108,106,36,9,65,0,65,0,16,22,11]⟩
def body : Wasm.Expr :=
  [.const (.int32 65536),.const (.int32 8),.getGlobal 5,.getGlobal 0,
   .relop .i32 (.i (.gt .u)),.if_ (.result (some .i32)) [.getGlobal 5] [.getGlobal 0],
   .binop .i32 (.i .mul),.binop .i32 (.i .add),.setGlobal 9,
   .const (.int32 0),.const (.int32 0),.call 22]
private instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) :=
  fun x y => match x,y with
  | .ok a,.ok b => if h:a=b then .isTrue (congrArg Except.ok h) else .isFalse (fun e=>h (Except.ok.inj e))
  | .error a,.error b => if h:a=b then .isTrue (congrArg Except.error h) else .isFalse (fun e=>h (Except.error.inj e))
  | .ok _,.error _ => .isFalse (by intro h; cases h)
  | .error _,.ok _ => .isFalse (by intro h; cases h)
/-- Exact remaining function body, decoded by the same foundation code reader. -/
theorem decoded : Wasm.Binary.complete (Wasm.Binary.codeBody Decoder.inlineType Decoder.expression)
    bytes.toByteSlice=.ok (#[],body) := by decide +kernel
/-- Reuse the codeBody certificate to expand the native function's empty locals. -/
theorem code_decoded : Wasm.Binary.complete Decoder.code bytes.toByteSlice=.ok ⟨[],body⟩ := by
  simpa using ParserComposition.code_body bytes.toByteSlice #[] body decoded
/-- Provenance to the exact preserved repaired binary, using its flat presentation. -/
theorem current_slice : EvconRepairBinary.bytes.extract 2665 2697=bytes := by
  rw [ModuleInitialization.current_bytes]
  decide +kernel
/-- Native36 in the explicit full candidate AST has exactly this body and no locals. -/
theorem candidate_body : ModuleImage.module.funcs[31]?=some ⟨.typeidx 1,[],body⟩ := by decide +kernel
end SectorLisp.WasmBridge.RunBody
#print axioms SectorLisp.WasmBridge.RunBody.decoded
#print axioms SectorLisp.WasmBridge.RunBody.code_decoded
#print axioms SectorLisp.WasmBridge.RunBody.current_slice
#print axioms SectorLisp.WasmBridge.RunBody.candidate_body
