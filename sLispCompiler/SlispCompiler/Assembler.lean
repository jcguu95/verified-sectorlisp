import SlispCompiler.Types
import SectorLisp.X86.RuntimeCore

namespace SlispCompiler
open SectorLisp.X86

/- The compiler's assembly IR has explicit relocations. Raw chunks are emitted
   only by the instruction constructors below, and are checked by the decoder. -/
inductive Asm where
  | label : Nat → Asm
  | bytes : List Nat → Asm
  | jump : Nat → Asm
  | call : Nat → Asm
  | branch : Condition → Nat → Asm
  deriving Repr

def Asm.size : Asm → Nat
  | .label _ => 0 | .bytes bs => bs.length
  | .jump _ | .call _ => 3
  -- Short conditional selects one of two near jumps, avoiding an ISA extension.
  | .branch _ _ => 8

def registerCode : Reg → Nat
  | .ax => 0 | .cx => 1 | .dx => 2 | .bx => 3
  | .sp => 4 | .bp => 5 | .si => 6 | .di => 7

def movImm (r : Reg) (n : Nat) : Asm := .bytes ([0xb8+registerCode r] ++ wordBytes n)
def movReg (dst src : Reg) : Asm := .bytes [0x89, 0xc0+8*registerCode src+registerCode dst]
def pushReg (r : Reg) : Asm := .bytes [0x50+registerCode r]
def popReg (r : Reg) : Asm := .bytes [0x58+registerCode r]
def aluReg (op : AluOperation) (dst src : Reg) : Asm :=
  .bytes [(match op with | .add => 0x01 | .sub => 0x29 | .cmp => 0x39),
    0xc0+8*registerCode src+registerCode dst]
def testReg (r : Reg) : Asm := .bytes [0x85,0xc0+9*registerCode r]
def cmpAx (n : Nat) : Asm := .bytes ([0x3d] ++ wordBytes n)

/- Always use a 16-bit displacement. SI/DI use DS, BP uses SS. -/
def rmCode : Reg → Nat
  | .si => 4 | .di => 5 | .bp => 6 | .bx => 7 | _ => 4
def load (dst base : Reg) (offset : Nat := 0) : Asm :=
  .bytes ([0x8b,0x80+8*registerCode dst+rmCode base] ++ wordBytes offset)
def store (base src : Reg) (offset : Nat := 0) : Asm :=
  .bytes ([0x89,0x80+8*registerCode src+rmCode base] ++ wordBytes offset)
def lea (dst base : Reg) (offset : Nat) : Asm :=
  .bytes ([0x8d,0x80+8*registerCode dst+rmCode base] ++ wordBytes offset)

def branchOpcode : Condition → Nat
  | .below => 0x72 | .belowOrEqual => 0x76 | .above => 0x77
  | .equal => 0x74 | .notEqual => 0x75 | .sign => 0x78 | .notSign => 0x79

def labelPositions (base : Nat) (items : List Asm) : Result (List (Nat × Nat)) := do
  let mut offset := base
  let mut labels := []
  for item in items do
    match item with
    | .label id =>
      if labels.any (fun p => p.1 == id) then throw (.invalid "duplicate assembly label")
      labels := (id,offset)::labels
    | _ => pure ()
    offset := offset + item.size
  return labels

def lookupLabel (labels : List (Nat × Nat)) (id : Nat) : Result Nat :=
  match labels.find? (fun p => p.1 == id) with
  | some (_,offset) => .ok offset
  | none => .error (.unknownLabel id)

def relativeBytes (target next : Nat) : List Nat :=
  wordBytes ((target+65536-next) % 65536)

/-- Emit instruction bytes after relocation labels have been fixed.  The
    returned offset is used for the final code-region capacity check. -/
def assembleBytes (layout : Layout) (items : List Asm) (labels : List (Nat × Nat)) :
    Result (Nat × Array Byte) := do
  let mut offset := layout.codeStart
  let mut output : Array Byte := #[]
  for item in items do
    let bs ← match item with
      | .label _ => pure []
      | .bytes bs => pure bs
      | .jump id => do
        let target ← lookupLabel labels id
        pure ([0xe9] ++ relativeBytes target (offset+3))
      | .call id => do
        let target ← lookupLabel labels id
        pure ([0xe8] ++ relativeBytes target (offset+3))
      | .branch cond id => do
        let target ← lookupLabel labels id
        pure ([branchOpcode cond,3,0xe9,3,0,0xe9] ++ relativeBytes target (offset+8))
    if bs.any (fun b => b > 255) then throw (.invalid "non-byte instruction encoding")
    for b in bs do output := output.push (BitVec.ofNat 8 b)
    offset := offset + item.size
  return (offset,output)

def assemble (layout : Layout) (items : List Asm) (external : List (Nat × Nat) := []) :
    Result (List Byte × List (Nat × Nat)) :=
  match labelPositions layout.codeStart items with
  | .error failure => .error failure
  | .ok own =>
      if own.any (fun p => external.any (fun q => p.1 == q.1)) then
        .error (.invalid "external assembly label collision")
      else
        let labels := own ++ external
        match assembleBytes layout items labels with
        | .error failure => .error failure
        | .ok (offset,output) =>
            if offset > layout.codeLimit then
              .error (.capacity "code overlaps the stack region")
            else .ok (output.toList,labels)

/-- Executable validation using the unchanged target decoder, not an opcode
    whitelist. The returned count covers every emitted byte exactly once. -/
def checkDecoded : Nat → List Nat → Result Nat
  | 0, [] => .ok 0
  | 0, _::_ => .error (.invalid "decoder validation exhausted")
  | _+1, [] => .ok 0
  | fuel+1, bytes@(_::_) => do
    let some (_,length) := RuntimeCore.decode bytes
      | throw (.invalid s!"target decoder rejected bytes {bytes.take 6}")
    if length == 0 || length > bytes.length then throw (.invalid "invalid decoded length")
    return 1 + (← checkDecoded fuel (bytes.drop length))

end SlispCompiler
