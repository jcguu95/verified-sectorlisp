import SectorLispWasm.Decoder

namespace SectorLisp.WasmBridge.ScanBody
open Wasm

def append : Wasm.Expr := [.getGlobal 9,.getLocal 0,.binop .i32 (.i .add),.const (.int32 1),
  .binop .i32 (.i .add),.call 7,
  .getGlobal 9,.getLocal 0,.binop .i32 (.i .add),.getLocal 1,.store .i32 (some .i8) ⟨0,0,0⟩,
  .getLocal 0,.const (.int32 1),.binop .i32 (.i .add),.setLocal 0]
def appendCheck : Wasm.Expr := [.getLocal 1,.const (.int32 32),.relop .i32 (.i (.gt .u)),
  .if_ (.result none) append []]
def repeatBranch (rule : I32) : Wasm.Expr := [.const (.int32 rule),.call 3,.getLocal 0,.call 26,.return_]
def spaceCheck : Wasm.Expr := [.getLocal 1,.const (.int32 32),.relop .i32 (.i (.le .u)),
  .if_ (.result none) (repeatBranch 25) []]
def continueCheck : Wasm.Expr := [.getLocal 2,.const (.int32 41),.relop .i32 (.i (.gt .u)),
  .getLocal 1,.const (.int32 41),.relop .i32 (.i (.gt .u)),.binop .i32 (.i .and),
  .if_ (.result none) (repeatBranch 26) []]
def finish : Wasm.Expr := [.const (.int32 27),.call 3,.getLocal 0,.const (.int32 9),
  .const (.int32 0),.call 5,.getLocal 0]
def body : Wasm.Expr := [.call 6,.getGlobal 8,.setLocal 1] ++ appendCheck ++
  [.call 25,.setLocal 2,.getLocal 2,.setGlobal 8] ++ spaceCheck ++ continueCheck ++ finish

private instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) :=
  fun x y => match x, y with
  | .ok a, .ok b => if h : a = b then .isTrue (congrArg Except.ok h)
      else .isFalse (fun h' => h (Except.ok.inj h'))
  | .error a, .error b => if h : a = b then .isTrue (congrArg Except.error h)
      else .isFalse (fun h' => h (Except.error.inj h'))
  | .ok _, .error _ => .isFalse (by intro h; cases h)
  | .error _, .ok _ => .isFalse (by intro h; cases h)

def bytes : ByteArray := ⟨#[107, 1, 2, 127, 16, 6, 35, 8, 33, 1, 32, 1, 65, 32, 75, 4, 64, 35, 9, 32, 0, 106, 65, 1, 106, 16, 7, 35, 9, 32, 0, 106, 32, 1, 58, 0, 0, 32, 0, 65, 1, 106, 33, 0, 11, 16, 25, 33, 2, 32, 2, 36, 8, 32, 1, 65, 32, 77, 4, 64, 65, 25, 16, 3, 32, 0, 16, 26, 15, 11, 32, 2, 65, 41, 75, 32, 1, 65, 41, 75, 113, 4, 64, 65, 26, 16, 3, 32, 0, 16, 26, 15, 11, 65, 27, 16, 3, 32, 0, 65, 9, 65, 0, 16, 5, 32, 0, 11]⟩

theorem decoded : Wasm.Binary.complete
    (Wasm.Binary.codeBody Decoder.inlineType Decoder.expression) bytes.toByteSlice =
      .ok (#[ (2,ValueType.i32) ],body) := by decide +kernel

end SectorLisp.WasmBridge.ScanBody
#print axioms SectorLisp.WasmBridge.ScanBody.decoded
