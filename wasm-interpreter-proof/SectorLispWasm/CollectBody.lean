import SectorLispWasm.Decoder

namespace SectorLisp.WasmBridge.CollectBody
open Wasm

/-- Exact length-delimited collect bytes at offsets1100–1207 of the shipped interpreter. -/
def bytes : ByteArray := ⟨#[106, 1, 6, 127, 35, 1, 33, 2, 32, 0, 32, 2, 32, 1, 16, 15, 33, 3, 35, 1, 32, 2, 107, 33, 4, 2, 64, 3, 64, 32, 5, 32, 4, 79, 13, 1, 65, 128, 128, 4, 32, 2, 32, 5, 106, 65, 8, 108, 106, 33, 6, 65, 128, 128, 4, 32, 0, 32, 5, 106, 65, 8, 108, 106, 33, 7, 32, 7, 32, 6, 40, 2, 0, 54, 2, 0, 32, 7, 32, 6, 40, 2, 4, 54, 2, 4, 32, 5, 65, 1, 106, 33, 5, 12, 0, 11, 11, 32, 0, 32, 4, 106, 36, 1, 32, 3, 11]⟩

def entryCode : Wasm.Expr :=
  [.getGlobal 1,.setLocal 2,.getLocal 0,.getLocal 2,.getLocal 1,.call 15,.setLocal 3,
   .getGlobal 1,.getLocal 2,.binop .i32 (.i .sub),.setLocal 4]

def test : Wasm.Expr := [.getLocal 5,.getLocal 4,.relop .i32 (.i (.ge .u)),.brIf 1]
def fromCode : Wasm.Expr :=
  [.const (.int32 65536),.getLocal 2,.getLocal 5,.binop .i32 (.i .add),
   .const (.int32 8),.binop .i32 (.i .mul),.binop .i32 (.i .add),.setLocal 6]
def toCode : Wasm.Expr :=
  [.const (.int32 65536),.getLocal 0,.getLocal 5,.binop .i32 (.i .add),
   .const (.int32 8),.binop .i32 (.i .mul),.binop .i32 (.i .add),.setLocal 7]
def cellCode : Wasm.Expr :=
  [.getLocal 7,.getLocal 6,.load .i32 none ⟨0,2,0⟩,.store .i32 none ⟨0,2,0⟩,
   .getLocal 7,.getLocal 6,.load .i32 none ⟨0,2,4⟩,.store .i32 none ⟨0,2,4⟩]
def advance : Wasm.Expr := [.getLocal 5,.const (.int32 1),.binop .i32 (.i .add),.setLocal 5,.br 0]
def moveBody : Wasm.Expr := test ++ fromCode ++ toCode ++ cellCode ++ advance
def move : Wasm.Expr := [.block (.result none) [.loop (.result none) moveBody]]
def suffix : Wasm.Expr := [.getLocal 0,.getLocal 4,.binop .i32 (.i .add),.setGlobal 1,.getLocal 3]
def body : Wasm.Expr := entryCode ++ move ++ suffix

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
      .ok (#[ (6,ValueType.i32) ],body) := by decide +kernel

end SectorLisp.WasmBridge.CollectBody
#print axioms SectorLisp.WasmBridge.CollectBody.decoded
