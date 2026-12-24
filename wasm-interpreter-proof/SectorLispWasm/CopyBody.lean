import SectorLispWasm.Decoder

namespace SectorLisp.WasmBridge.CopyBody
open Wasm

/-- Exact length-delimited copy bytes at offsets960–1100 of the pinned interpreter. -/
def bytes : ByteArray := ⟨#[138, 1, 1, 5, 127, 16, 6, 32, 2, 65, 128, 128, 2, 73, 4, 64, 65, 22, 16, 3, 32, 2, 15, 11, 32, 2, 65, 128, 128, 2, 107, 65, 2, 118, 33, 3, 32, 3, 32, 0, 73, 4, 64, 65, 23, 16, 3, 32, 2, 15, 11, 65, 24, 16, 3, 32, 3, 32, 1, 73, 65, 16, 65, 0, 16, 5, 65, 128, 128, 4, 32, 3, 65, 8, 108, 106, 33, 4, 32, 4, 40, 2, 0, 33, 5, 32, 4, 40, 2, 4, 33, 6, 32, 0, 32, 1, 32, 5, 16, 15, 33, 5, 32, 0, 32, 1, 32, 6, 16, 15, 33, 6, 35, 1, 33, 7, 32, 5, 32, 6, 16, 12, 26, 65, 128, 128, 2, 32, 0, 32, 7, 32, 1, 107, 106, 65, 4, 108, 106, 11]⟩

def atomBranch : Wasm.Expr := [.const (.int32 22),.call 3,.getLocal 2,.return_]
def oldBranch : Wasm.Expr := [.const (.int32 23),.call 3,.getLocal 2,.return_]
def atomCheck : Wasm.Expr :=
  [.getLocal 2,.const (.int32 32768),.relop .i32 (.i (.lt .u)),.if_ (.result none) atomBranch []]
def indexCode : Wasm.Expr :=
  [.getLocal 2,.const (.int32 32768),.binop .i32 (.i .sub),.const (.int32 2),
   .binop .i32 (.i (.shr .u)),.setLocal 3]
def oldCheck : Wasm.Expr :=
  [.getLocal 3,.getLocal 0,.relop .i32 (.i (.lt .u)),.if_ (.result none) oldBranch []]

def recurseCode : Wasm.Expr :=
  [.const (.int32 24),.call 3,.getLocal 3,.getLocal 1,.relop .i32 (.i (.lt .u)),
   .const (.int32 16),.const (.int32 0),.call 5,
   .const (.int32 65536),.getLocal 3,.const (.int32 8),.binop .i32 (.i .mul),.binop .i32 (.i .add),.setLocal 4,
   .getLocal 4,.load .i32 none ⟨0,2,0⟩,.setLocal 5,
   .getLocal 4,.load .i32 none ⟨0,2,4⟩,.setLocal 6,
   .getLocal 0,.getLocal 1,.getLocal 5,.call 15,.setLocal 5,
   .getLocal 0,.getLocal 1,.getLocal 6,.call 15,.setLocal 6,
   .getGlobal 1,.setLocal 7,.getLocal 5,.getLocal 6,.call 12,.drop,
   .const (.int32 32768),.getLocal 0,.getLocal 7,.getLocal 1,.binop .i32 (.i .sub),
   .binop .i32 (.i .add),.const (.int32 4),.binop .i32 (.i .mul),.binop .i32 (.i .add)]

def body : Wasm.Expr := [.call 6] ++ atomCheck ++ indexCode ++ oldCheck ++ recurseCode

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
      .ok (#[ (5,ValueType.i32) ],body) := by decide +kernel

end SectorLisp.WasmBridge.CopyBody
#print axioms SectorLisp.WasmBridge.CopyBody.decoded
