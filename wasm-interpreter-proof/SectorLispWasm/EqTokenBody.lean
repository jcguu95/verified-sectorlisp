import SectorLispWasm.Decoder

namespace SectorLisp.WasmBridge.EqTokenBody
open Wasm

def no : Wasm.Expr := [.const (.int32 0),.return_]
def address : Wasm.Expr := [.getLocal 0,.getLocal 1,.binop .i32 (.i .add)]
def boundCheck : Wasm.Expr := address ++ [.const (.int32 32768),.relop .i32 (.i (.ge .u)),.if_ (.result none) no []]
def nulCheck : Wasm.Expr := address ++ [.load .i32 (some (.i8,.u)) ⟨0,0,0⟩,.if_ (.result none) no []]
def test : Wasm.Expr := [.getLocal 2,.getLocal 1,.relop .i32 (.i (.ge .u)),.brIf 1]
def nameByte : Wasm.Expr := [.getLocal 0,.getLocal 2,.binop .i32 (.i .add),.load .i32 (some (.i8,.u)) ⟨0,0,0⟩]
def tokenByte : Wasm.Expr := [.getGlobal 9,.getLocal 2,.binop .i32 (.i .add),.load .i32 (some (.i8,.u)) ⟨0,0,0⟩]
def different : Wasm.Expr := nameByte ++ tokenByte ++ [.relop .i32 (.i .ne),.if_ (.result none) no []]
def advance : Wasm.Expr := [.getLocal 2,.const (.int32 1),.binop .i32 (.i .add),.setLocal 2,.br 0]
def loopBody : Wasm.Expr := test ++ different ++ advance
def compareLoop : Wasm.Expr := [.block (.result none) [.loop (.result none) loopBody]]
def body : Wasm.Expr := boundCheck ++ nulCheck ++ compareLoop ++ [.const (.int32 1)]

private instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) :=
  fun x y => match x, y with
  | .ok a, .ok b => if h:a=b then .isTrue (congrArg Except.ok h) else .isFalse (fun h' =>h (Except.ok.inj h'))
  | .error a, .error b => if h:a=b then .isTrue (congrArg Except.error h) else .isFalse (fun h' =>h (Except.error.inj h'))
  | .ok _, .error _ => .isFalse (by intro h; cases h)
  | .error _, .ok _ => .isFalse (by intro h; cases h)

def bytes : ByteArray := ⟨#[81, 1, 1, 127, 32, 0, 32, 1, 106, 65, 128, 128, 2, 79, 4, 64, 65, 0, 15, 11, 32, 0, 32, 1, 106, 45, 0, 0, 4, 64, 65, 0, 15, 11, 2, 64, 3, 64, 32, 2, 32, 1, 79, 13, 1, 32, 0, 32, 2, 106, 45, 0, 0, 35, 9, 32, 2, 106, 45, 0, 0, 71, 4, 64, 65, 0, 15, 11, 32, 2, 65, 1, 106, 33, 2, 12, 0, 11, 11, 65, 1, 11]⟩

theorem decoded : Wasm.Binary.complete (Wasm.Binary.codeBody Decoder.inlineType Decoder.expression) bytes.toByteSlice =
    .ok (#[ (1,ValueType.i32) ],body) := by decide +kernel

end SectorLisp.WasmBridge.EqTokenBody
#print axioms SectorLisp.WasmBridge.EqTokenBody.decoded
