import SectorLispWasm.Decoder

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace SectorLisp.WasmBridge.InternBody
open Wasm

def hitReturn : Wasm.Expr := [.const (.int32 32),.call 3,.getLocal 2,.return_]
def check : Wasm.Expr := [.getLocal 2,.getLocal 0,.call 27,.if_ (.result none) hitReturn []]
def builtinTest : Wasm.Expr := [.getLocal 1,.const (.int32 12),.relop .i32 (.i (.ge .u)),.brIf 1]
def builtinAddress : Wasm.Expr := [.const (.int32 32768),.getLocal 1,.const (.int32 4),.binop .i32 (.i .mul),
  .binop .i32 (.i .add),.load .i32 none ⟨0,2,0⟩,.setLocal 2]
def builtinAdvance : Wasm.Expr := [.getLocal 1,.const (.int32 1),.binop .i32 (.i .add),.setLocal 1,.br 0]
def builtinBody : Wasm.Expr := builtinTest ++ builtinAddress ++ check ++ builtinAdvance
def builtins : Wasm.Expr := [.block (.result none) [.loop (.result none) builtinBody]]
def nameTest : Wasm.Expr := [.getLocal 2,.getGlobal 2,.relop .i32 (.i (.ge .u)),.brIf 1]
def nulTest : Wasm.Expr := [.getLocal 2,.load .i32 (some (.i8,.u)) ⟨0,0,0⟩,.testop .i32 .eqz,.brIf 1]
def nameAdvance : Wasm.Expr := [.getLocal 2,.const (.int32 1),.binop .i32 (.i .add),.setLocal 2,.br 0]
def nulBody : Wasm.Expr := nulTest ++ nameAdvance
def nulLoop : Wasm.Expr := [.block (.result none) [.loop (.result none) nulBody]]
def nameBody : Wasm.Expr := nameTest ++ check ++ nulLoop ++ nameAdvance
def names : Wasm.Expr := [.block (.result none) [.loop (.result none) nameBody]]
def cache : Wasm.Expr := [.getLocal 0,.const (.int32 1),.binop .i32 (.i .add),.setGlobal 7]
def namesEntry : Wasm.Expr := [.const (.int32 478),.setLocal 2]
def newEntry : Wasm.Expr := [.const (.int32 33),.call 3,.getGlobal 2,.setLocal 2,
  .getLocal 2,.getLocal 0,.binop .i32 (.i .add),.const (.int32 1),.binop .i32 (.i .add),.setLocal 3]
def capacity : Wasm.Expr := [.getLocal 3,.getGlobal 6,.relop .i32 (.i (.le .u)),
  .getLocal 3,.const (.int32 32768),.relop .i32 (.i (.le .u)),.binop .i32 (.i .and),
  .const (.int32 3),.const (.int32 0),.call 5]
def copyEntry : Wasm.Expr := [.const (.int32 0),.setLocal 1]
def copyTest : Wasm.Expr := [.getLocal 1,.getLocal 0,.relop .i32 (.i (.ge .u)),.brIf 1]
def copyStore : Wasm.Expr := [.getLocal 2,.getLocal 1,.binop .i32 (.i .add),
  .getGlobal 9,.getLocal 1,.binop .i32 (.i .add),.load .i32 (some (.i8,.u)) ⟨0,0,0⟩,
  .store .i32 (some .i8) ⟨0,0,0⟩]
def copyBody : Wasm.Expr := copyTest ++ copyStore ++ builtinAdvance
def copyLoop : Wasm.Expr := [.block (.result none) [.loop (.result none) copyBody]]
def finish : Wasm.Expr := [.getLocal 2,.getLocal 0,.binop .i32 (.i .add),.const (.int32 0),
  .store .i32 (some .i8) ⟨0,0,0⟩,.getLocal 3,.setGlobal 2,.getLocal 2]
def suffix : Wasm.Expr := namesEntry ++ names ++ newEntry ++ capacity ++ copyEntry ++ copyLoop ++ finish
def body : Wasm.Expr := cache ++ builtins ++ suffix

private instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) :=
  fun x y => match x, y with
  | .ok a, .ok b => if h:a=b then .isTrue (congrArg Except.ok h) else .isFalse (fun h' =>h (Except.ok.inj h'))
  | .error a, .error b => if h:a=b then .isTrue (congrArg Except.error h) else .isFalse (fun h' =>h (Except.error.inj h'))
  | .ok _, .error _ => .isFalse (by intro h; cases h)
  | .error _, .ok _ => .isFalse (by intro h; cases h)

def bytes : ByteArray := ⟨#[225, 1, 1, 3, 127, 32, 0, 65, 1, 106, 36, 7, 2, 64, 3, 64, 32, 1, 65, 12, 79, 13, 1, 65, 128, 128, 2, 32, 1, 65, 4, 108, 106, 40, 2, 0, 33, 2, 32, 2, 32, 0, 16, 27, 4, 64, 65, 32, 16, 3, 32, 2, 15, 11, 32, 1, 65, 1, 106, 33, 1, 12, 0, 11, 11, 65, 222, 3, 33, 2, 2, 64, 3, 64, 32, 2, 35, 2, 79, 13, 1, 32, 2, 32, 0, 16, 27, 4, 64, 65, 32, 16, 3, 32, 2, 15, 11, 2, 64, 3, 64, 32, 2, 45, 0, 0, 69, 13, 1, 32, 2, 65, 1, 106, 33, 2, 12, 0, 11, 11, 32, 2, 65, 1, 106, 33, 2, 12, 0, 11, 11, 65, 33, 16, 3, 35, 2, 33, 2, 32, 2, 32, 0, 106, 65, 1, 106, 33, 3, 32, 3, 35, 6, 77, 32, 3, 65, 128, 128, 2, 77, 113, 65, 3, 65, 0, 16, 5, 65, 0, 33, 1, 2, 64, 3, 64, 32, 1, 32, 0, 79, 13, 1, 32, 2, 32, 1, 106, 35, 9, 32, 1, 106, 45, 0, 0, 58, 0, 0, 32, 1, 65, 1, 106, 33, 1, 12, 0, 11, 11, 32, 2, 32, 0, 106, 65, 0, 58, 0, 0, 32, 3, 36, 2, 32, 2, 11]⟩

theorem decoded : Wasm.Binary.complete (Wasm.Binary.codeBody Decoder.inlineType Decoder.expression) bytes.toByteSlice =
    .ok (#[ (3,ValueType.i32) ],body) := by decide +kernel

end SectorLisp.WasmBridge.InternBody
#print axioms SectorLisp.WasmBridge.InternBody.decoded
