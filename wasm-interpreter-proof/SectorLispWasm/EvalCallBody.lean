import SectorLispWasm.Decoder

set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace SectorLisp.WasmBridge.EvalCallBody
open Wasm

/-- Exact post-predicate refetch and the skipped-clause early return. -/
def evconSkipped : Wasm.Expr := [.const (.int32 8),.call 3,.getLocal 5,.getLocal 1,.call 18,.return_]
def evcon : Wasm.Expr := [.call 6,.getLocal 0,.const (.int32 15),.const (.int32 0),.call 5,
  .getLocal 0,.call 10,.setLocal 2,.getLocal 0,.call 11,.drop,
  .getLocal 2,.call 10,.setLocal 3,.getLocal 2,.call 11,.drop,
  .getLocal 3,.getLocal 1,.call 22,.setLocal 4,
  .getLocal 0,.call 10,.setLocal 2,.getLocal 0,.call 11,.setLocal 5,
  .getLocal 4,.testop .i32 .eqz,.if_ (.result none) evconSkipped [],
  .const (.int32 7),.call 3,.getLocal 2,.call 11,.call 10,.getLocal 1,.call 22]

/-- Anonymous Apply refetches the body after actual Pairlis. -/
def anonymous : Wasm.Expr := [.const (.int32 9),.call 3,.getLocal 0,.call 10,.drop,
  .getLocal 0,.call 11,.setLocal 3,.getLocal 3,.call 10,.setLocal 4,.getLocal 3,.call 11,.drop,
  .getLocal 4,.getLocal 1,.getLocal 2,.call 14,.setLocal 5,
  .getLocal 3,.call 11,.call 10,.getLocal 5,.call 22,.return_]
def resolve : Wasm.Expr := [.const (.int32 10),.call 3,.getLocal 0,.getLocal 2,.call 13,
  .getLocal 1,.getLocal 2,.call 19,.return_]
def atom : Wasm.Expr := [.const (.int32 13),.call 3,.getLocal 6,.const (.int32 32768),
  .relop .i32 (.i (.lt .u)),.if_ (.result (some .i32)) [.const (.int32 4)] [.const (.int32 0)],.return_]
def read : Wasm.Expr := [.const (.int32 16),.call 3,.call 31,.return_]
def print : Wasm.Expr := [.const (.int32 17),.call 3,.const (.int32 28),.getLocal 2,.const (.int32 65535),
  .binop .i32 (.i .and),.const (.int32 16),.binop .i32 (.i .shl),.binop .i32 (.i .or),.setLocal 9,
  .getLocal 1,.testop .i32 .eqz,.if_ (.result none)
    [.getLocal 9,.const (.int32 13),.call 32,.setLocal 9] [],
  .getLocal 6,.getLocal 9,.call 34,.const (.int32 65535),.binop .i32 (.i .and),.call 8,.return_]
def car : Wasm.Expr := [.const (.int32 14),.call 3,.getLocal 6,.call 10,.return_]
def cdr : Wasm.Expr := [.const (.int32 15),.call 3,.getLocal 6,.call 11,.return_]
def cons : Wasm.Expr := [.const (.int32 12),.call 3,.getLocal 6,.getLocal 8,.call 12,.return_]
def apply : Wasm.Expr := [.call 6,
  .getLocal 0,.const (.int32 32768),.relop .i32 (.i (.ge .u)),.if_ (.result none) anonymous [],
  .getLocal 0,.const (.int32 50),.relop .i32 (.i (.gt .u)),.if_ (.result none) resolve [],
  .getLocal 1,.call 10,.setLocal 6,.getLocal 1,.call 11,.setLocal 7,
  .getLocal 0,.const (.int32 50),.relop .i32 (.i .eq),.if_ (.result none) atom [],
  .getLocal 0,.const (.int32 23),.relop .i32 (.i .eq),.if_ (.result none) read [],
  .getLocal 0,.const (.int32 28),.relop .i32 (.i .eq),.if_ (.result none) print [],
  .getLocal 0,.const (.int32 34),.relop .i32 (.i .eq),.if_ (.result none) car [],
  .getLocal 0,.const (.int32 42),.relop .i32 (.i (.lt .u)),.if_ (.result none) cdr [],
  .getLocal 7,.call 10,.setLocal 8,.getLocal 7,.call 11,.drop,
  .getLocal 0,.const (.int32 42),.relop .i32 (.i .eq),.if_ (.result none) cons [],
  .const (.int32 11),.call 3,.getLocal 6,.getLocal 8,.relop .i32 (.i .eq),
  .if_ (.result (some .i32)) [.const (.int32 4)] [.const (.int32 0)]]

/-- Application saves the pre-Evlis heap frontier for its final collect. It does not tick. -/
def application : Wasm.Expr := [.const (.int32 4),.call 3,.getGlobal 1,.setLocal 3,
  .getLocal 1,.getLocal 2,.call 17,.setLocal 4,
  .getLocal 0,.getLocal 4,.getLocal 2,.call 19,.setLocal 5,.getLocal 3,.getLocal 5,.call 16]
def quoted : Wasm.Expr := [.const (.int32 2),.call 3,.getLocal 3,.call 10,.return_]
def conditional : Wasm.Expr := [.const (.int32 3),.call 3,.getLocal 3,.getLocal 1,.call 18,.return_]
/-- Dynamic Eval increments only global11 before reading the node's fields. -/
def dynamic : Wasm.Expr := [.getGlobal 11,.const (.int32 1),.binop .i32 (.i .add),.setGlobal 11,
  .getLocal 0,.call 10,.setLocal 2,.getLocal 0,.call 11,.setLocal 3,
  .getLocal 2,.const (.int32 12),.relop .i32 (.i .eq),.if_ (.result none) quoted [],
  .getLocal 2,.const (.int32 18),.relop .i32 (.i .eq),.if_ (.result none) conditional [],
  .getLocal 2,.getLocal 3,.getLocal 1,.call 20]

private instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) :=
  fun x y => match x, y with
  | .ok a, .ok b => if h:a=b then .isTrue (congrArg Except.ok h) else .isFalse (fun h' =>h (Except.ok.inj h'))
  | .error a, .error b => if h:a=b then .isTrue (congrArg Except.error h) else .isFalse (fun h' =>h (Except.error.inj h'))
  | .ok _, .error _ => .isFalse (by intro h; cases h)
  | .error _, .ok _ => .isFalse (by intro h; cases h)


def evconBytes : ByteArray := ⟨#[87,1,4,127,16,6,32,0,65,15,65,0,16,5,32,0,16,10,33,2,32,0,16,11,26,32,2,16,10,33,3,32,2,16,11,26,32,3,32,1,16,22,33,4,32,0,16,10,33,2,32,0,16,11,33,5,32,4,69,4,64,65,8,16,3,32,5,32,1,16,18,15,11,65,7,16,3,32,2,16,11,16,10,32,1,16,22,11]⟩
theorem evcon_decoded : Wasm.Binary.complete
    (Wasm.Binary.codeBody Decoder.inlineType Decoder.expression) evconBytes.toByteSlice =
      .ok (#[ (4,ValueType.i32) ],evcon) := by decide +kernel

def applyBytes : ByteArray := ⟨#[151,2,1,7,127,16,6,32,0,65,128,128,2,79,4,64,65,9,16,3,32,0,16,10,26,32,0,16,11,33,3,32,3,16,10,33,4,32,3,16,11,26,32,4,32,1,32,2,16,14,33,5,32,3,16,11,16,10,32,5,16,22,15,11,32,0,65,50,75,4,64,65,10,16,3,32,0,32,2,16,13,32,1,32,2,16,19,15,11,32,1,16,10,33,6,32,1,16,11,33,7,32,0,65,50,70,4,64,65,13,16,3,32,6,65,128,128,2,73,4,127,65,4,5,65,0,11,15,11,32,0,65,23,70,4,64,65,16,16,3,16,31,15,11,32,0,65,28,70,4,64,65,17,16,3,65,28,32,2,65,255,255,3,113,65,16,116,114,33,9,32,1,69,4,64,32,9,65,13,16,32,33,9,11,32,6,32,9,16,34,65,255,255,3,113,16,8,15,11,32,0,65,34,70,4,64,65,14,16,3,32,6,16,10,15,11,32,0,65,42,73,4,64,65,15,16,3,32,6,16,11,15,11,32,7,16,10,33,8,32,7,16,11,26,32,0,65,42,70,4,64,65,12,16,3,32,6,32,8,16,12,15,11,65,11,16,3,32,6,32,8,70,4,127,65,4,5,65,0,11,11]⟩
theorem apply_decoded : Wasm.Binary.complete
    (Wasm.Binary.codeBody Decoder.inlineType Decoder.expression) applyBytes.toByteSlice =
      .ok (#[ (7,ValueType.i32) ],apply) := by decide +kernel

def applicationBytes : ByteArray := ⟨#[36,1,3,127,65,4,16,3,35,1,33,3,32,1,32,2,16,17,33,4,32,0,32,4,32,2,16,19,33,5,32,3,32,5,16,16,11]⟩
theorem application_decoded : Wasm.Binary.complete
    (Wasm.Binary.codeBody Decoder.inlineType Decoder.expression) applicationBytes.toByteSlice =
      .ok (#[ (3,ValueType.i32) ],application) := by decide +kernel

def dynamicBytes : ByteArray := ⟨#[67,1,2,127,35,11,65,1,106,36,11,32,0,16,10,33,2,32,0,16,11,33,3,32,2,65,12,70,4,64,65,2,16,3,32,3,16,10,15,11,32,2,65,18,70,4,64,65,3,16,3,32,3,32,1,16,18,15,11,32,2,32,3,32,1,16,20,11]⟩
theorem dynamic_decoded : Wasm.Binary.complete
    (Wasm.Binary.codeBody Decoder.inlineType Decoder.expression) dynamicBytes.toByteSlice =
      .ok (#[ (2,ValueType.i32) ],dynamic) := by decide +kernel

end SectorLisp.WasmBridge.EvalCallBody
#print axioms SectorLisp.WasmBridge.EvalCallBody.evcon_decoded
#print axioms SectorLisp.WasmBridge.EvalCallBody.apply_decoded
#print axioms SectorLisp.WasmBridge.EvalCallBody.application_decoded
#print axioms SectorLisp.WasmBridge.EvalCallBody.dynamic_decoded
