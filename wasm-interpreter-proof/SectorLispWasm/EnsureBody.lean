import SectorLispWasm.Decoder

namespace SectorLisp.WasmBridge.EnsureBody
open Wasm

/-- Exact length-delimited ensure bytes at offsets 482–527 of the pinned module. -/
def bytes : ByteArray := ⟨#[44, 1, 2, 127, 32, 0, 65, 255, 255, 3, 106, 65, 16, 118, 33, 1, 32, 1, 63, 0, 75, 4, 64, 32, 1, 63, 0, 107, 64, 0, 33, 2, 32, 2, 65, 127, 71, 65, 18, 32, 0, 16, 5, 11, 11]⟩

def growth : Wasm.Expr :=
  [.getLocal 1,.currentMemory 0,.binop .i32 (.i .sub),.growMemory 0,.setLocal 2,
   .getLocal 2,.const (.int32 (-1)),.relop .i32 (.i .ne),
   .const (.int32 18),.getLocal 0,.call 5]

def prefixCode : Wasm.Expr :=
  [.getLocal 0,.const (.int32 65535),.binop .i32 (.i .add),
   .const (.int32 16),.binop .i32 (.i (.shr .u)),.setLocal 1]

def body : Wasm.Expr := prefixCode ++
  [.getLocal 1,.currentMemory 0,.relop .i32 (.i (.gt .u)),.if_ (.result none) growth []]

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
      .ok (#[ (2,ValueType.i32) ],body) := by decide +kernel

end SectorLisp.WasmBridge.EnsureBody
#print axioms SectorLisp.WasmBridge.EnsureBody.decoded
