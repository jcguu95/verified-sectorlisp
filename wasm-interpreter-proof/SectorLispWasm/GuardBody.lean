import SectorLispWasm.Decoder

namespace SectorLisp.WasmBridge.GuardBody
open Wasm

/-- Exact length-delimited require and tick bodies; binary correspondence is in Binary.lean. -/
def requireBytes : ByteArray := ⟨#[15, 0, 32, 0, 69, 4, 64, 32, 1, 32, 2, 16, 4, 0, 11, 11]⟩

def tickBytes : ByteArray := ⟨#[24, 0, 35, 3, 65, 1, 65, 0, 16, 5, 35, 3, 65, 1, 107, 36, 3, 35, 4, 65, 1, 106, 36, 4, 11]⟩

def requireBody : Wasm.Expr :=
  [.getLocal 0, .testop .i32 .eqz,
   .if_ (.result none) [.getLocal 1,.getLocal 2,.call 4,.unreachable] []]

def tickBody : Wasm.Expr :=
  [.getGlobal 3,.const (.int32 1),.const (.int32 0),.call 5,
   .getGlobal 3,.const (.int32 1),.binop .i32 (.i .sub),.setGlobal 3,
   .getGlobal 4,.const (.int32 1),.binop .i32 (.i .add),.setGlobal 4]

private instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) :=
  fun x y => match x, y with
  | .ok a, .ok b => if h : a = b then .isTrue (congrArg Except.ok h)
      else .isFalse (fun h' => h (Except.ok.inj h'))
  | .error a, .error b => if h : a = b then .isTrue (congrArg Except.error h)
      else .isFalse (fun h' => h (Except.error.inj h'))
  | .ok _, .error _ => .isFalse (by intro h; cases h)
  | .error _, .ok _ => .isFalse (by intro h; cases h)


theorem require_decoded : Wasm.Binary.complete
    (Wasm.Binary.codeBody Decoder.inlineType Decoder.expression) requireBytes.toByteSlice =
      .ok (#[],requireBody) := by decide +kernel

theorem tick_decoded : Wasm.Binary.complete
    (Wasm.Binary.codeBody Decoder.inlineType Decoder.expression) tickBytes.toByteSlice =
      .ok (#[],tickBody) := by decide +kernel

end SectorLisp.WasmBridge.GuardBody
#print axioms SectorLisp.WasmBridge.GuardBody.require_decoded
#print axioms SectorLisp.WasmBridge.GuardBody.tick_decoded
