import Wasm.Binary

namespace SectorLisp.WasmBridge.Decoder
open Wasm
open Wasm.Binary

private def failure {α : Type} (message : String) : Reader α :=
  fun s => .error ⟨s.start, message⟩

private def expect (wanted : UInt8) : Reader Unit := do
  if (← byte) != wanted then failure "unexpected byte in supported Core grammar"

/-- This interpreter's function/local types are all i32. Other types are rejected. -/
def inlineType : Reader ValueType := do
  expect 0x7f
  return .i32

/-- Remaining scalar/call/memory payloads. Control and branch grammar is supplied by Iris-Wasm. -/
def leaf (tag : UInt8) : Reader BasicInstruction := do
  match tag with
  | 0x00 => return .unreachable
  | 0x01 => return .nop
  | 0x10 => return .call (← u32)
  | 0x11 =>
    let t ← u32
    if (← u32) != 0 then failure "only table zero is supported"
    return .callIndirect t
  | 0x1a => return .drop
  | 0x1b => return .select
  | 0x20 | 0x21 | 0x22 | 0x23 | 0x24 => variablePayload tag
  | 0x28 => return .load .i32 none (← memArg)
  | 0x2d => return .load .i32 (some (.i8,.u)) (← memArg)
  | 0x2f => return .load .i32 (some (.i16,.u)) (← memArg)
  | 0x36 => return .store .i32 none (← memArg)
  | 0x3a => return .store .i32 (some .i8) (← memArg)
  | 0x3f => return .currentMemory (← u32)
  | 0x40 => return .growMemory (← u32)
  | _ => numericPayload tag

def expression : Reader Wasm.Expr := structuredExpr inlineType leaf

def functionType : Reader FunctionType := do
  expect 0x60
  return .tf (← vector inlineType).toList (← vector inlineType).toList

private def nameBytes : Reader Name := do
  let text ← name
  return text.toUTF8.data.toList.map (fun b => BitVec.ofNat 8 b.toNat)

def importFunction : Reader ModuleImport := do
  let mod ← nameBytes
  let field ← nameBytes
  expect 0
  return ⟨mod,field,.func (← u32)⟩

def table : Reader ModuleTable := do
  expect 0x70
  let (aw,lim) ← limits
  if aw != .i32 then failure "only i32 table indices are supported"
  return ⟨⟨lim,.funcref⟩⟩

def global : Reader ModuleGlob := do
  let t ← inlineType
  let mutability ← byte
  let mut_ ← match mutability with
    | 0 => pure Mutability.immut
    | 1 => pure Mutability.mut
    | _ => failure "invalid mutability"
  return ⟨⟨mut_,t⟩,← expression⟩

def readExport : Reader ModuleExport := do
  let field ← nameBytes
  let kind ← byte
  let index ← u32
  let desc ← match kind with
    | 0 => pure (.func (.funcidx index))
    | 1 => pure (.table (.tableidx index))
    | 2 => pure (.mem (.memidx index))
    | 3 => pure (.global (.globalidx index))
    | _ => failure "invalid export kind"
  return ⟨field,desc⟩

def code : Reader CodeFunc := do
  let (groups,body) ← codeBody inlineType expression
  let locals := groups.toList.flatMap fun (n,t) => List.replicate n t
  return ⟨locals,body⟩

def dataSegment : Reader ModuleData := do
  let flag ← u32
  let index ← match flag with
    | 0 => pure 0
    | 2 => u32
    | _ => failure "only active data segments are supported"
  let offset ← expression
  let payload ← take (← u32)
  return ⟨.memidx index, offset,
    payload.toByteArray.data.toList.map (fun b => BitVec.ofNat 8 b.toNat)⟩

def element : Reader ModuleElement := do
  expect 0
  let offset ← expression
  let functions ← vector u32
  return ⟨.tableidx 0,offset,functions.toList.map Funcidx.funcidx⟩

/-- Section-fold state shared with the segmented decoding proof. -/
structure Acc where
  module : Module := ⟨[],[],[],[],[],[],[],none,[],[]⟩
  functionTypes : List Nat := []
  code : List CodeFunc := []

/-- Actual section reader exposed for compositional decoding certificates. -/
def readSection (a : Acc) : Section → Reader Acc
  | .types => do return {a with module := {a.module with types := (← vector functionType).toList}}
  | .imports => do return {a with module := {a.module with imports := (← vector importFunction).toList}}
  | .functions => do return {a with functionTypes := (← vector u32).toList}
  | .tables => do return {a with module := {a.module with tables := (← vector table).toList}}
  | .memories => do return {a with module := {a.module with mems := (← vector memoryType).toList}}
  | .globals => do return {a with module := {a.module with globals := (← vector global).toList}}
  | .exports => do return {a with module := {a.module with exports := (← vector readExport).toList}}
  | .start => do return {a with module := {a.module with start := some ⟨.funcidx (← u32)⟩}}
  | .elements => do return {a with module := {a.module with elem := (← vector element).toList}}
  | .code => do return {a with code := (← vector code).toList}
  | .data => do return {a with module := {a.module with data := (← vector dataSegment).toList}}
  | _ => failure "section outside the supported interpreter subset"

/-- The pinned interpreter's Core subset, yielding Iris-Wasm's actual Module AST.
This is syntax decoding, not module validation or interpreter correctness. -/
def decode (bytes : ByteArray) : Except DecodeError Module := do
  let a ← foldSections bytes ({} : Acc) readSection
  if a.functionTypes.length != a.code.length then throw ⟨0,"function/code count mismatch"⟩
  let funcs := List.zipWith (fun t c => (⟨.typeidx t,c.locals,c.expr⟩ : ModuleFunc)) a.functionTypes a.code
  return {a.module with funcs := funcs}

end SectorLisp.WasmBridge.Decoder
