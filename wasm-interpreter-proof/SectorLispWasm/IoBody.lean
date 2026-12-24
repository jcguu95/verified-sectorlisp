import SectorLispWasm.Decoder

namespace SectorLisp.WasmBridge.IoBody
open Wasm

def emitByteBytes : ByteArray := ⟨#[16, 0, 32, 0, 16, 1, 65, 1, 32, 0, 65, 0, 65, 2, 16, 2, 11]⟩
def emitCharacterBytes : ByteArray := ⟨#[35, 0, 32, 0, 65, 13, 70, 4, 64, 65, 38, 16, 3, 5, 65, 39, 16, 3, 11, 32, 0, 16, 23, 32, 0, 65, 13, 70, 4, 64, 65, 10, 16, 23, 11, 11]⟩
def readKeyBytes : ByteArray := ⟨#[62, 1, 1, 127, 16, 0, 33, 0, 32, 0, 65, 0, 78, 65, 7, 65, 0, 16, 5, 32, 0, 65, 255, 0, 77, 65, 8, 65, 0, 16, 5, 32, 0, 36, 7, 65, 0, 32, 0, 65, 0, 65, 0, 16, 2, 32, 0, 16, 24, 32, 0, 65, 13, 70, 4, 127, 65, 10, 5, 32, 0, 11, 11]⟩
def putBytes : ByteArray := ⟨#[32, 0, 32, 1, 16, 24, 32, 0, 65, 16, 118, 65, 128, 28, 32, 1, 65, 13, 70, 4, 127, 65, 10, 5, 32, 1, 11, 106, 65, 16, 116, 114, 11]⟩

def emitByte : Wasm.Expr := [.getLocal 0,.call 1,.const (.int32 1),.getLocal 0,
  .const (.int32 0),.const (.int32 2),.call 2]
def crTest : Wasm.Expr := [.getLocal 0,.const (.int32 13),.relop .i32 (.i .eq)]
def crHit : Wasm.Expr := [.const (.int32 38),.call 3]
def ordinaryHit : Wasm.Expr := [.const (.int32 39),.call 3]
def lf : Wasm.Expr := [.const (.int32 10),.call 23]
def hitCheck : Wasm.Expr := crTest ++ [.if_ (.result none) crHit ordinaryHit]
def lfCheck : Wasm.Expr := crTest ++ [.if_ (.result none) lf []]
def emitCharacter : Wasm.Expr := hitCheck ++ [.getLocal 0,.call 23] ++ lfCheck

def readKey : Wasm.Expr := [.call 0,.setLocal 0,.getLocal 0,.const (.int32 0),.relop .i32 (.i (.ge .s)),
  .const (.int32 7),.const (.int32 0),.call 5,.getLocal 0,.const (.int32 127),.relop .i32 (.i (.le .u)),
  .const (.int32 8),.const (.int32 0),.call 5,.getLocal 0,.setGlobal 7,
  .const (.int32 0),.getLocal 0,.const (.int32 0),.const (.int32 0),.call 2,
  .getLocal 0,.call 24,.getLocal 0,.const (.int32 13),.relop .i32 (.i .eq),
  .if_ (.result (some .i32)) [.const (.int32 10)] [.getLocal 0]]
def put : Wasm.Expr := [.getLocal 1,.call 24,.getLocal 0,.const (.int32 16),.binop .i32 (.i (.shr .u)),
  .const (.int32 3584),.getLocal 1,.const (.int32 13),.relop .i32 (.i .eq),
  .if_ (.result (some .i32)) [.const (.int32 10)] [.getLocal 1],.binop .i32 (.i .add),
  .const (.int32 16),.binop .i32 (.i .shl),.binop .i32 (.i .or)]

private instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) :=
  fun x y => match x, y with
  | .ok a, .ok b => if h : a = b then .isTrue (congrArg Except.ok h)
      else .isFalse (fun h' => h (Except.ok.inj h'))
  | .error a, .error b => if h : a = b then .isTrue (congrArg Except.error h)
      else .isFalse (fun h' => h (Except.error.inj h'))
  | .ok _, .error _ => .isFalse (by intro h; cases h)
  | .error _, .ok _ => .isFalse (by intro h; cases h)


theorem emitByte_decoded : Wasm.Binary.complete
    (Wasm.Binary.codeBody Decoder.inlineType Decoder.expression) emitByteBytes.toByteSlice =
      .ok (#[],emitByte) := by decide +kernel

theorem emitCharacter_decoded : Wasm.Binary.complete
    (Wasm.Binary.codeBody Decoder.inlineType Decoder.expression) emitCharacterBytes.toByteSlice =
      .ok (#[],emitCharacter) := by decide +kernel

theorem readKey_decoded : Wasm.Binary.complete
    (Wasm.Binary.codeBody Decoder.inlineType Decoder.expression) readKeyBytes.toByteSlice =
      .ok (#[ (1,ValueType.i32) ],readKey) := by decide +kernel

theorem put_decoded : Wasm.Binary.complete
    (Wasm.Binary.codeBody Decoder.inlineType Decoder.expression) putBytes.toByteSlice =
      .ok (#[],put) := by decide +kernel

end SectorLisp.WasmBridge.IoBody
#print axioms SectorLisp.WasmBridge.IoBody.emitByte_decoded
#print axioms SectorLisp.WasmBridge.IoBody.emitCharacter_decoded
#print axioms SectorLisp.WasmBridge.IoBody.readKey_decoded
#print axioms SectorLisp.WasmBridge.IoBody.put_decoded
