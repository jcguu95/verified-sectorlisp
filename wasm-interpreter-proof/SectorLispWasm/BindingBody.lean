import SectorLispWasm.Decoder

namespace SectorLisp.WasmBridge.BindingBody
open Wasm

/-- Complete native lookup body: guards, four field reads, first matching binding or recursion. -/
def assocHit : Wasm.Expr := [.const (.int32 18),.call 3,.getLocal 5,.return_]
def assocRest : Wasm.Expr := [.getLocal 1,.const (.int32 10),.const (.int32 0),.call 5,
  .getLocal 1,.const (.int32 32768),.relop .i32 (.i (.ge .u)),.const (.int32 11),.const (.int32 0),.call 5,
  .getLocal 1,.call 10,.setLocal 2,.getLocal 1,.call 11,.setLocal 3,
  .getLocal 2,.const (.int32 32768),.relop .i32 (.i (.ge .u)),.const (.int32 12),.const (.int32 0),.call 5,
  .getLocal 2,.call 10,.setLocal 4,.getLocal 2,.call 11,.setLocal 5,
  .getLocal 4,.getLocal 0,.relop .i32 (.i .eq),.if_ (.result none) assocHit [],
  .const (.int32 19),.call 3,.getLocal 0,.getLocal 3,.call 13]
def assoc : Wasm.Expr := [.call 6]++assocRest

/-- NIL returns the existing environment; nonempty binding allocates before recursing. -/
def pairlisNil : Wasm.Expr := [.const (.int32 20),.call 3,.getLocal 2,.return_]
def pairlisCheck : Wasm.Expr := [.getLocal 0,.testop .i32 .eqz,.if_ (.result none) pairlisNil []]
def pairlisRest : Wasm.Expr := [.const (.int32 21),.call 3,
  .getLocal 0,.const (.int32 32768),.relop .i32 (.i (.ge .u)),.const (.int32 13),.const (.int32 0),.call 5,
  .getLocal 1,.const (.int32 32768),.relop .i32 (.i (.ge .u)),.const (.int32 14),.const (.int32 0),.call 5,
  .getLocal 0,.call 10,.setLocal 3,.getLocal 0,.call 11,.setLocal 4,
  .getLocal 1,.call 10,.setLocal 5,.getLocal 1,.call 11,.setLocal 6,
  .getLocal 3,.getLocal 5,.call 12,.setLocal 7,
  .getLocal 4,.getLocal 6,.getLocal 7,.getLocal 2,.call 12,.call 14]
def pairlis : Wasm.Expr := [.call 6]++pairlisCheck++pairlisRest

private instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) :=
  fun x y => match x, y with
  | .ok a, .ok b => if h:a=b then .isTrue (congrArg Except.ok h) else .isFalse (fun h' =>h (Except.ok.inj h'))
  | .error a, .error b => if h:a=b then .isTrue (congrArg Except.error h) else .isFalse (fun h' =>h (Except.error.inj h'))
  | .ok _, .error _ => .isFalse (by intro h; cases h)
  | .error _, .ok _ => .isFalse (by intro h; cases h)

def assocBytes : ByteArray := ⟨#[89,1,4,127,16,6,32,1,65,10,65,0,16,5,32,1,65,128,128,2,79,65,11,65,0,16,5,32,1,16,10,33,2,32,1,16,11,33,3,32,2,65,128,128,2,79,65,12,65,0,16,5,32,2,16,10,33,4,32,2,16,11,33,5,32,4,32,0,70,4,64,65,18,16,3,32,5,15,11,65,19,16,3,32,0,32,3,16,13,11]⟩
theorem assoc_decoded : Wasm.Binary.complete
    (Wasm.Binary.codeBody Decoder.inlineType Decoder.expression) assocBytes.toByteSlice =
      .ok (#[ (4,ValueType.i32) ],assoc) := by decide +kernel

def pairlisBytes : ByteArray := ⟨#[93,1,5,127,16,6,32,0,69,4,64,65,20,16,3,32,2,15,11,65,21,16,3,32,0,65,128,128,2,79,65,13,65,0,16,5,32,1,65,128,128,2,79,65,14,65,0,16,5,32,0,16,10,33,3,32,0,16,11,33,4,32,1,16,10,33,5,32,1,16,11,33,6,32,3,32,5,16,12,33,7,32,4,32,6,32,7,32,2,16,12,16,14,11]⟩
theorem pairlis_decoded : Wasm.Binary.complete
    (Wasm.Binary.codeBody Decoder.inlineType Decoder.expression) pairlisBytes.toByteSlice =
      .ok (#[ (5,ValueType.i32) ],pairlis) := by decide +kernel

end SectorLisp.WasmBridge.BindingBody
#print axioms SectorLisp.WasmBridge.BindingBody.assoc_decoded
#print axioms SectorLisp.WasmBridge.BindingBody.pairlis_decoded
