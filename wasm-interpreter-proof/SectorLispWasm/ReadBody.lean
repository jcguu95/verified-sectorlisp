import SectorLispWasm.Decoder

namespace SectorLisp.WasmBridge.ReadBody
open Wasm

def lengthTest : Wasm.Expr := [.getLocal 0,.const (.int32 1),.relop .i32 (.i .eq)]
def scratchByte : Wasm.Expr := [.getGlobal 9,.load .i32 (some (.i8,.u)) ⟨0,0,0⟩]
def tokenTest (byte : I32) : Wasm.Expr := lengthTest ++ scratchByte ++
  [.const (.int32 byte),.relop .i32 (.i .eq),.binop .i32 (.i .and)]
def objectList : Wasm.Expr := [.const (.int32 29),.call 3,.call 30,.return_]
def objectAtom : Wasm.Expr := [.const (.int32 28),.call 3,.getLocal 0,.call 28]
def objectCheck : Wasm.Expr := tokenTest 40 ++ [.if_ (.result none) objectList []]
def objectBody : Wasm.Expr := [.call 6] ++ objectCheck ++ objectAtom

def listNil : Wasm.Expr := [.const (.int32 30),.call 3,.const (.int32 0),.return_]
def listCons : Wasm.Expr := [.const (.int32 31),.call 3,.getLocal 0,.call 29,.setLocal 1,
  .call 30,.setLocal 2,.getLocal 1,.getLocal 2,.call 12]
def listScan : Wasm.Expr := [.const (.int32 0),.call 26,.setLocal 0]
def listCheck : Wasm.Expr := tokenTest 41 ++ [.if_ (.result none) listNil []]
def listBody : Wasm.Expr := [.call 6] ++ listScan ++ listCheck ++ listCons

def valueEntry : Wasm.Expr := [.getGlobal 7,.const (.int32 255),.binop .i32 (.i .and),.setGlobal 8]
def valueBody : Wasm.Expr := valueEntry ++ [.const (.int32 0),.call 26,.call 29]

private instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) :=
  fun x y => match x, y with
  | .ok a, .ok b => if h:a=b then .isTrue (congrArg Except.ok h) else .isFalse (fun h' =>h (Except.ok.inj h'))
  | .error a, .error b => if h:a=b then .isTrue (congrArg Except.error h) else .isFalse (fun h' =>h (Except.error.inj h'))
  | .ok _, .error _ => .isFalse (by intro h; cases h)
  | .error _, .ok _ => .isFalse (by intro h; cases h)

def objectBytes : ByteArray := ⟨#[36, 0, 16, 6, 32, 0, 65, 1, 70, 35, 9, 45, 0, 0, 65, 40, 70, 113, 4, 64, 65, 29, 16, 3, 16, 30, 15, 11, 65, 28, 16, 3, 32, 0, 16, 28, 11]⟩
theorem object_decoded : Wasm.Binary.complete
    (Wasm.Binary.codeBody Decoder.inlineType Decoder.expression) objectBytes.toByteSlice =
      .ok (#[],objectBody) := by decide +kernel

def listBytes : ByteArray := ⟨#[56, 1, 3, 127, 16, 6, 65, 0, 16, 26, 33, 0, 32, 0, 65, 1, 70, 35, 9, 45, 0, 0, 65, 41, 70, 113, 4, 64, 65, 30, 16, 3, 65, 0, 15, 11, 65, 31, 16, 3, 32, 0, 16, 29, 33, 1, 16, 30, 33, 2, 32, 1, 32, 2, 16, 12, 11]⟩
theorem list_decoded : Wasm.Binary.complete
    (Wasm.Binary.codeBody Decoder.inlineType Decoder.expression) listBytes.toByteSlice =
      .ok (#[ (3,ValueType.i32) ],listBody) := by decide +kernel

def valueBytes : ByteArray := ⟨#[16, 0, 35, 7, 65, 255, 1, 113, 36, 8, 65, 0, 16, 26, 16, 29, 11]⟩
theorem value_decoded : Wasm.Binary.complete
    (Wasm.Binary.codeBody Decoder.inlineType Decoder.expression) valueBytes.toByteSlice =
      .ok (#[],valueBody) := by decide +kernel

end SectorLisp.WasmBridge.ReadBody
#print axioms SectorLisp.WasmBridge.ReadBody.object_decoded
#print axioms SectorLisp.WasmBridge.ReadBody.list_decoded
#print axioms SectorLisp.WasmBridge.ReadBody.value_decoded
