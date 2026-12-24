import SectorLispWasm.Decoder

namespace SectorLisp.WasmBridge.EvalBody
open Wasm

def nilBranch (rule : I32) : Wasm.Expr := [.const (.int32 rule),.call 3,.const (.int32 0),.return_]
def nilCheck (rule : I32) : Wasm.Expr := [.getLocal 0,.testop .i32 .eqz,.if_ (.result none) (nilBranch rule) []]
def evlisRest : Wasm.Expr := [.const (.int32 6),.call 3,.getLocal 0,.call 10,.setLocal 2,
  .getLocal 0,.call 11,.setLocal 3,.getLocal 2,.getLocal 1,.call 22,.setLocal 4,
  .getLocal 3,.getLocal 1,.call 17,.setLocal 5,.getLocal 4,.getLocal 5,.call 12]
def evlis : Wasm.Expr := [.call 6]++nilCheck 5++evlisRest

def symbolBranch : Wasm.Expr := [.const (.int32 1),.call 3,.getLocal 0,.getLocal 1,.call 13,.return_]
def indexedBranch : Wasm.Expr := [.getLocal 1,.getLocal 2,.callIndirect 0,.return_]
def evalRest : Wasm.Expr := [.getLocal 0,.const (.int32 32768),.relop .i32 (.i (.lt .u)),
  .if_ (.result none) symbolBranch [],.getLocal 0,.call 9,.drop,
  .getLocal 0,.const (.int32 32768),.binop .i32 (.i .sub),.const (.int32 2),.binop .i32 (.i (.shr .u)),
  .setLocal 2,.getLocal 2,.getGlobal 0,.relop .i32 (.i (.lt .u)),.if_ (.result none) indexedBranch [],
  .getLocal 0,.getLocal 1,.call 21]
def eval : Wasm.Expr := [.call 6]++nilCheck 0++evalRest

private instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) :=
  fun x y => match x, y with
  | .ok a, .ok b => if h:a=b then .isTrue (congrArg Except.ok h) else .isFalse (fun h' =>h (Except.ok.inj h'))
  | .error a, .error b => if h:a=b then .isTrue (congrArg Except.error h) else .isFalse (fun h' =>h (Except.error.inj h'))
  | .ok _, .error _ => .isFalse (by intro h; cases h)
  | .error _, .ok _ => .isFalse (by intro h; cases h)

def evlisBytes : ByteArray := ⟨#[57,1,4,127,16,6,32,0,69,4,64,65,5,16,3,65,0,15,11,65,6,16,3,32,0,16,10,33,2,32,0,16,11,33,3,32,2,32,1,16,22,33,4,32,3,32,1,16,17,33,5,32,4,32,5,16,12,11]⟩
theorem evlis_decoded : Wasm.Binary.complete
    (Wasm.Binary.codeBody Decoder.inlineType Decoder.expression) evlisBytes.toByteSlice =
      .ok (#[ (4,ValueType.i32) ],evlis) := by decide +kernel

def evalBytes : ByteArray := ⟨#[79,1,1,127,16,6,32,0,69,4,64,65,0,16,3,65,0,15,11,32,0,65,128,128,2,73,4,64,65,1,16,3,32,0,32,1,16,13,15,11,32,0,16,9,26,32,0,65,128,128,2,107,65,2,118,33,2,32,2,35,0,73,4,64,32,1,32,2,17,0,0,15,11,32,0,32,1,16,21,11]⟩
theorem eval_decoded : Wasm.Binary.complete
    (Wasm.Binary.codeBody Decoder.inlineType Decoder.expression) evalBytes.toByteSlice =
      .ok (#[ (1,ValueType.i32) ],eval) := by decide +kernel

end SectorLisp.WasmBridge.EvalBody
#print axioms SectorLisp.WasmBridge.EvalBody.evlis_decoded
#print axioms SectorLisp.WasmBridge.EvalBody.eval_decoded
