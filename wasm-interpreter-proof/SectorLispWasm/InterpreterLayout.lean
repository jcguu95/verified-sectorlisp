import SectorLispWasm.Binary

set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace SectorLisp.WasmBridge.InterpreterLayout
open Wasm

/-- Typed global declarations use the pinned i32 scalar and initializer decoder. -/
def globalDeclaration : Wasm.Binary.Reader ModuleGlob := do
  let t ← Decoder.inlineType
  let mutable ← Wasm.Binary.mutability
  return ⟨⟨if mutable then .mut else .immut,t⟩,← Decoder.expression⟩

def global (mutable : Bool) (value : I32) : ModuleGlob :=
  ⟨⟨if mutable then .mut else .immut,.i32⟩,[.const (.int32 value)]⟩
/-- Original direct interpreter globals, in their actual binary order. -/
def globals : Array ModuleGlob := #[global false 0,global true 0,global true 478,
  global true 1000000,global true 0,global true 1000000,global true 32768,
  global true 0,global true 0,global true 0,global true 0,global true 0]

def tableDeclaration : Wasm.Binary.Reader ModuleTable := do
  if (← Wasm.Binary.byte) != 0x70 then throw ⟨0,"expected funcref table"⟩
  let (aw,limits) ← Wasm.Binary.limits
  if aw != .i32 then throw ⟨0,"expected i32 table limits"⟩
  return ⟨⟨limits,.funcref⟩⟩
def tables : Array ModuleTable := #[⟨⟨⟨0,none⟩,.funcref⟩⟩]

private instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) :=
  fun x y => match x, y with
  | .ok a, .ok b => if h:a=b then .isTrue (congrArg Except.ok h) else .isFalse (fun h' =>h (Except.ok.inj h'))
  | .error a, .error b => if h:a=b then .isTrue (congrArg Except.error h) else .isFalse (fun h' =>h (Except.error.inj h'))
  | .ok _, .error _ => .isFalse (by intro h; cases h)
  | .error _, .ok _ => .isFalse (by intro h; cases h)

def globalsBytes : ByteArray := ⟨#[12,127,0,65,0,11,127,1,65,0,11,127,1,65,222,3,11,127,1,65,192,132,61,11,127,1,65,0,11,127,1,65,192,132,61,11,127,1,65,128,128,2,11,127,1,65,0,11,127,1,65,0,11,127,1,65,0,11,127,1,65,0,11,127,1,65,0,11]⟩
theorem globals_decoded : Wasm.Binary.complete (Wasm.Binary.vector globalDeclaration) globalsBytes.toByteSlice = .ok globals := by decide +kernel

def tablesBytes : ByteArray := ⟨#[1,112,0,0]⟩
theorem tables_decoded : Wasm.Binary.complete (Wasm.Binary.vector tableDeclaration) tablesBytes.toByteSlice = .ok tables := by decide +kernel

/-- The first declaration is immutable zero; no compiled-expression table entries exist. -/
theorem initial_count_zero : globals[0]?=some (global false 0) := rfl
theorem table_empty : tables[0]?=some ⟨⟨⟨0,none⟩,.funcref⟩⟩ := rfl

/-- Exact shipped binary global section, not merely a separate declaration list. -/
theorem globals_binary_decoded : Wasm.Binary.complete (Wasm.Binary.vector globalDeclaration)
    (Binary.bytes.extract 212 280).toByteSlice=.ok globals := by
  rw [Binary.interpreterGlobals_slice]; exact globals_decoded

/-- Exact shipped binary table section declares one empty table. -/
theorem tables_binary_decoded : Wasm.Binary.complete (Wasm.Binary.vector tableDeclaration)
    (Binary.bytes.extract 199 203).toByteSlice=.ok tables := by
  rw [Binary.interpreterTables_slice]; exact tables_decoded

end SectorLisp.WasmBridge.InterpreterLayout
#print axioms SectorLisp.WasmBridge.InterpreterLayout.globals_decoded
#print axioms SectorLisp.WasmBridge.InterpreterLayout.tables_decoded
#print axioms SectorLisp.WasmBridge.InterpreterLayout.initial_count_zero
#print axioms SectorLisp.WasmBridge.InterpreterLayout.table_empty
#print axioms SectorLisp.WasmBridge.InterpreterLayout.globals_binary_decoded
#print axioms SectorLisp.WasmBridge.InterpreterLayout.tables_binary_decoded
