import SectorLispWasm.Decoder

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace SectorLisp.WasmBridge.FieldBody
open Wasm
def decodeBytes : ByteArray := ⟨#[24, 0, 32, 0, 65, 128, 128, 2, 73, 32, 0, 65, 3, 113, 69, 114, 65, 6, 32, 0, 16, 5, 32, 0, 11]⟩
def addrBytes : ByteArray := ⟨#[87, 1, 1, 127, 32, 0, 65, 128, 128, 2, 73, 4, 64, 32, 0, 65, 3, 106, 65, 128, 128, 2, 73, 65, 5, 32, 0, 16, 5, 32, 0, 47, 1, 0, 16, 8, 26, 32, 0, 47, 1, 2, 16, 8, 26, 32, 0, 15, 11, 32, 0, 16, 8, 26, 32, 0, 65, 128, 128, 2, 107, 65, 2, 118, 33, 1, 32, 1, 35, 1, 73, 65, 4, 32, 1, 16, 5, 65, 128, 128, 4, 32, 1, 65, 8, 108, 106, 11]⟩
def carBytes : ByteArray := ⟨#[31, 1, 1, 127, 32, 0, 16, 9, 33, 1, 32, 0, 65, 128, 128, 2, 73, 4, 127, 32, 1, 47, 1, 0, 5, 32, 1, 40, 2, 0, 11, 11]⟩
def cdrBytes : ByteArray := ⟨#[31, 1, 1, 127, 32, 0, 16, 9, 33, 1, 32, 0, 65, 128, 128, 2, 73, 4, 127, 32, 1, 47, 1, 2, 5, 32, 1, 40, 2, 4, 11, 11]⟩

def decode : Wasm.Expr := [.getLocal 0,.const (.int32 32768),.relop .i32 (.i (.lt .u)),
  .getLocal 0,.const (.int32 3),.binop .i32 (.i .and),.testop .i32 .eqz,.binop .i32 (.i .or),
  .const (.int32 6),.getLocal 0,.call 5,.getLocal 0]
def addrAtom : Wasm.Expr := [.getLocal 0,.const (.int32 3),.binop .i32 (.i .add),
  .const (.int32 32768),.relop .i32 (.i (.lt .u)),.const (.int32 5),.getLocal 0,.call 5,
  .getLocal 0,.load .i32 (some (.i16,.u)) ⟨0,1,0⟩,.call 8,.drop,
  .getLocal 0,.load .i32 (some (.i16,.u)) ⟨0,1,2⟩,.call 8,.drop,.getLocal 0,.return_]
def addrCheck : Wasm.Expr := [.getLocal 0,.const (.int32 32768),.relop .i32 (.i (.lt .u)),
  .if_ (.result none) addrAtom []]
def addrCell : Wasm.Expr := [.getLocal 0,.call 8,.drop,.getLocal 0,.const (.int32 32768),
  .binop .i32 (.i .sub),.const (.int32 2),.binop .i32 (.i (.shr .u)),.setLocal 1,
  .getLocal 1,.getGlobal 1,.relop .i32 (.i (.lt .u)),.const (.int32 4),.getLocal 1,.call 5,
  .const (.int32 65536),.getLocal 1,.const (.int32 8),.binop .i32 (.i .mul),.binop .i32 (.i .add)]
def addr : Wasm.Expr := addrCheck ++ addrCell

def car : Wasm.Expr := [.getLocal 0,.call 9,.setLocal 1,.getLocal 0,.const (.int32 32768),
  .relop .i32 (.i (.lt .u)),.if_ (.result (some .i32))
    [.getLocal 1,.load .i32 (some (.i16,.u)) ⟨0,1,0⟩] [.getLocal 1,.load .i32 none ⟨0,2,0⟩]]
def cdr : Wasm.Expr := [.getLocal 0,.call 9,.setLocal 1,.getLocal 0,.const (.int32 32768),
  .relop .i32 (.i (.lt .u)),.if_ (.result (some .i32))
    [.getLocal 1,.load .i32 (some (.i16,.u)) ⟨0,1,2⟩] [.getLocal 1,.load .i32 none ⟨0,2,4⟩]]

private instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) :=
  fun x y => match x, y with
  | .ok a, .ok b => if h : a = b then .isTrue (congrArg Except.ok h)
      else .isFalse (fun h' => h (Except.ok.inj h'))
  | .error a, .error b => if h : a = b then .isTrue (congrArg Except.error h)
      else .isFalse (fun h' => h (Except.error.inj h'))
  | .ok _, .error _ => .isFalse (by intro h; cases h)
  | .error _, .ok _ => .isFalse (by intro h; cases h)

theorem decode_decoded : Wasm.Binary.complete
    (Wasm.Binary.codeBody Decoder.inlineType Decoder.expression) decodeBytes.toByteSlice =
      .ok (#[],decode) := by decide +kernel

theorem addr_decoded : Wasm.Binary.complete
    (Wasm.Binary.codeBody Decoder.inlineType Decoder.expression) addrBytes.toByteSlice =
      .ok (#[ (1,ValueType.i32) ],addr) := by decide +kernel

theorem car_decoded : Wasm.Binary.complete
    (Wasm.Binary.codeBody Decoder.inlineType Decoder.expression) carBytes.toByteSlice =
      .ok (#[ (1,ValueType.i32) ],car) := by decide +kernel

theorem cdr_decoded : Wasm.Binary.complete
    (Wasm.Binary.codeBody Decoder.inlineType Decoder.expression) cdrBytes.toByteSlice =
      .ok (#[ (1,ValueType.i32) ],cdr) := by decide +kernel

end SectorLisp.WasmBridge.FieldBody
#print axioms SectorLisp.WasmBridge.FieldBody.decode_decoded
#print axioms SectorLisp.WasmBridge.FieldBody.addr_decoded
#print axioms SectorLisp.WasmBridge.FieldBody.car_decoded
#print axioms SectorLisp.WasmBridge.FieldBody.cdr_decoded
