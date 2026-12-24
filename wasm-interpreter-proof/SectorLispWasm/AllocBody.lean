import SectorLispWasm.Decoder

namespace SectorLisp.WasmBridge.AllocBody
open Wasm

/-- Length-delimited alloc body extracted from the pinned module at byte offsets 704–776. The exact slice correspondence is proved by Binary.alloc_slice. -/
def bytes : ByteArray := ⟨#[71, 1, 2, 127, 16, 6, 35, 1, 33, 2, 32, 2, 35, 5, 73, 65, 2, 65, 0, 16, 5, 65, 128, 128, 4, 32, 2, 65, 8, 108, 106, 33, 3, 32, 3, 65, 8, 106, 16, 7, 32, 3, 32, 0, 54, 2, 0, 32, 3, 32, 1, 54, 2, 4, 32, 2, 65, 1, 106, 36, 1, 65, 128, 128, 2, 32, 2, 65, 4, 108, 106, 11]⟩

def body : Wasm.Expr :=
  [.call 6, .getGlobal 1, .setLocal 2,
   .getLocal 2, .getGlobal 5, .relop .i32 (.i (.lt .u)),
   .const (.int32 2), .const (.int32 0), .call 5,
   .const (.int32 65536), .getLocal 2, .const (.int32 8),
   .binop .i32 (.i .mul), .binop .i32 (.i .add), .setLocal 3,
   .getLocal 3, .const (.int32 8), .binop .i32 (.i .add), .call 7,
   .getLocal 3, .getLocal 0, .store .i32 none ⟨0,2,0⟩,
   .getLocal 3, .getLocal 1, .store .i32 none ⟨0,2,4⟩,
   .getLocal 2, .const (.int32 1), .binop .i32 (.i .add), .setGlobal 1,
   .const (.int32 32768), .getLocal 2, .const (.int32 4),
   .binop .i32 (.i .mul), .binop .i32 (.i .add)]

private instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) :=
  fun x y => match x, y with
  | .ok a, .ok b => if h : a = b then .isTrue (congrArg Except.ok h)
      else .isFalse (fun h' => h (Except.ok.inj h'))
  | .error a, .error b => if h : a = b then .isTrue (congrArg Except.error h)
      else .isFalse (fun h' => h (Except.error.inj h'))
  | .ok _, .error _ => .isFalse (by intro h; cases h)
  | .error _, .ok _ => .isFalse (by intro h; cases h)

theorem decoded : Wasm.Binary.complete
    (Wasm.Binary.codeBody Decoder.inlineType Decoder.expression) bytes.toByteSlice =
      .ok (#[ (2, ValueType.i32) ],body) := by decide +kernel

end SectorLisp.WasmBridge.AllocBody
#print axioms SectorLisp.WasmBridge.AllocBody.decoded
