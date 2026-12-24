import SectorLispWasm.Decoder

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace SectorLisp.WasmBridge.PrintBody
open Wasm

def nameBytes : ByteArray := ⟨#[52, 1, 1, 127, 16, 6, 32, 0, 65, 128, 128, 2, 73, 65, 17, 65, 0, 16, 5, 32, 0, 45, 0, 0, 33, 2, 32, 2, 69, 4, 64, 32, 1, 65, 128, 126, 113, 15, 11, 32, 0, 65, 1, 106, 32, 1, 32, 2, 16, 32, 16, 33, 11]⟩
def objectBytes : ByteArray := ⟨#[33, 0, 16, 6, 32, 0, 65, 128, 128, 2, 73, 4, 64, 65, 34, 16, 3, 32, 0, 32, 1, 16, 33, 15, 11, 32, 0, 65, 40, 32, 1, 16, 35, 11]⟩
def listBytes : ByteArray := ⟨#[89, 1, 3, 127, 16, 6, 32, 0, 16, 10, 33, 3, 32, 0, 16, 11, 33, 4, 32, 3, 32, 2, 32, 1, 16, 32, 16, 34, 33, 5, 32, 4, 65, 128, 128, 2, 79, 4, 64, 65, 36, 16, 3, 32, 4, 65, 32, 32, 5, 16, 35, 15, 11, 32, 4, 69, 4, 64, 65, 35, 16, 3, 32, 5, 65, 41, 16, 32, 15, 11, 65, 37, 16, 3, 32, 4, 32, 5, 65, 249, 1, 16, 32, 16, 34, 65, 41, 16, 32, 11]⟩

def nameGuard : Wasm.Expr := [.getLocal 0,.const (.int32 32768),.relop .i32 (.i (.lt .u)),
  .const (.int32 17),.const (.int32 0),.call 5]
def nameLoad : Wasm.Expr := [.getLocal 0,.load .i32 (some (.i8,.u)) ⟨0,0,0⟩,.setLocal 2]
def nameReturn : Wasm.Expr := [.getLocal 1,.const (.int32 (-256)),.binop .i32 (.i .and),.return_]
def nameCheck : Wasm.Expr := [.getLocal 2,.testop .i32 .eqz,.if_ (.result none) nameReturn []]
def nameRecurse : Wasm.Expr := [.getLocal 0,.const (.int32 1),.binop .i32 (.i .add),
  .getLocal 1,.getLocal 2,.call 32,.call 33]
def name : Wasm.Expr := [.call 6] ++ nameGuard ++ nameLoad ++ nameCheck ++ nameRecurse

def object : Wasm.Expr := [.call 6,.getLocal 0,.const (.int32 32768),.relop .i32 (.i (.lt .u)),
  .if_ (.result none) [.const (.int32 34),.call 3,.getLocal 0,.getLocal 1,.call 33,.return_] [],
  .getLocal 0,.const (.int32 40),.getLocal 1,.call 35]
def list : Wasm.Expr := [.call 6,.getLocal 0,.call 10,.setLocal 3,.getLocal 0,.call 11,.setLocal 4,
  .getLocal 3,.getLocal 2,.getLocal 1,.call 32,.call 34,.setLocal 5,
  .getLocal 4,.const (.int32 32768),.relop .i32 (.i (.ge .u)),
  .if_ (.result none) [.const (.int32 36),.call 3,.getLocal 4,.const (.int32 32),.getLocal 5,.call 35,.return_] [],
  .getLocal 4,.testop .i32 .eqz,
  .if_ (.result none) [.const (.int32 35),.call 3,.getLocal 5,.const (.int32 41),.call 32,.return_] [],
  .const (.int32 37),.call 3,.getLocal 4,.getLocal 5,.const (.int32 249),.call 32,.call 34,
  .const (.int32 41),.call 32]

private instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) :=
  fun x y => match x, y with
  | .ok a, .ok b => if h : a = b then .isTrue (congrArg Except.ok h)
      else .isFalse (fun h' => h (Except.ok.inj h'))
  | .error a, .error b => if h : a = b then .isTrue (congrArg Except.error h)
      else .isFalse (fun h' => h (Except.error.inj h'))
  | .ok _, .error _ => .isFalse (by intro h; cases h)
  | .error _, .ok _ => .isFalse (by intro h; cases h)

theorem name_decoded : Wasm.Binary.complete
    (Wasm.Binary.codeBody Decoder.inlineType Decoder.expression) nameBytes.toByteSlice =
      .ok (#[ (1,ValueType.i32) ],name) := by decide +kernel

theorem object_decoded : Wasm.Binary.complete
    (Wasm.Binary.codeBody Decoder.inlineType Decoder.expression) objectBytes.toByteSlice =
      .ok (#[],object) := by decide +kernel

theorem list_decoded : Wasm.Binary.complete
    (Wasm.Binary.codeBody Decoder.inlineType Decoder.expression) listBytes.toByteSlice =
      .ok (#[ (3,ValueType.i32) ],list) := by decide +kernel

end SectorLisp.WasmBridge.PrintBody
#print axioms SectorLisp.WasmBridge.PrintBody.name_decoded
#print axioms SectorLisp.WasmBridge.PrintBody.object_decoded
#print axioms SectorLisp.WasmBridge.PrintBody.list_decoded
