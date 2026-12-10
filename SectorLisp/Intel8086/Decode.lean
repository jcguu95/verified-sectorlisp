import SectorLisp.Intel8086.Instruction

/-!
First coherent parser batch: raw prefixes, every 16-bit ModR/M address,
displacements/immediates, MOV/ALU/TEST/XCHG. Printed 4-18--4-35.
Pending documented families are distinguished from unused encodings.
All length measurements include prefixes and use the supplied byte list.
-/
namespace SectorLisp.Intel8086
namespace Decode

abbrev Parser (α : Type) := List Byte → Except DecodeError (α × List Byte)

def byte : Parser Byte
  | [] => .error (.needMore 1)
  | value :: rest => .ok (value, rest)

def word : Parser Word
  | [] => .error (.needMore 2)
  | [_] => .error (.needMore 1)
  | low :: high :: rest =>
      .ok (BitVec.ofNat 16 (low.toNat + 256 * high.toNat), rest)

def signedByte (value : Byte) : Word :=
  BitVec.ofNat 16 (if value.toNat < 128 then value.toNat else value.toNat + 65280)

def immediate (width : Width) : Parser (Value width) :=
  match width with
  | .byte => byte
  | .word => word

def reg8 (code : Nat) : ByteReg :=
  match code % 8 with
  | 0 => .al | 1 => .cl | 2 => .dl | 3 => .bl
  | 4 => .ah | 5 => .ch | 6 => .dh | _ => .bh

def reg16 (code : Nat) : Reg :=
  match code % 8 with
  | 0 => .ax | 1 => .cx | 2 => .dx | 3 => .bx
  | 4 => .sp | 5 => .bp | 6 => .si | _ => .di

def register (width : Width) (code : Nat) : Register width :=
  match width with
  | .byte => reg8 code
  | .word => reg16 code

def accumulator (width : Width) : Register width :=
  register width 0

def eaForm (code : Nat) : EAForm :=
  match code % 8 with
  | 0 => .bxsi | 1 => .bxdi | 2 => .bpsi | 3 => .bpdi
  | 4 => .si | 5 => .di | 6 => .bp | _ => .bx

def modRM (width : Width) : Parser (Nat × Operand width) := fun input => do
  let (encoded, rest) ← byte input
  let mode := encoded.toNat / 64
  let extension := encoded.toNat / 8 % 8
  let rm := encoded.toNat % 8
  if mode = 3 then
    return ((extension, .reg (register width rm)), rest)
  else if mode = 0 then
    if rm = 6 then
      let (displacement, next) ← word rest
      return ((extension, .mem ⟨.direct, displacement, .word⟩), next)
    else
      return ((extension, .mem ⟨eaForm rm, 0, .none⟩), rest)
  else if mode = 1 then
    let (displacement, next) ← byte rest
    return ((extension, .mem ⟨eaForm rm, signedByte displacement, .byte⟩), next)
  else
    let (displacement, next) ← word rest
    return ((extension, .mem ⟨eaForm rm, displacement, .word⟩), next)

def rawPrefix (value : Byte) : Option RawPrefix :=
  match value.toNat with
  | 38 => some (.segment .es)
  | 46 => some (.segment .cs)
  | 54 => some (.segment .ss)
  | 62 => some (.segment .ds)
  | 240 => some .lock
  | 242 => some (.repeat .f2)
  | 243 => some (.repeat .f3)
  | _ => none

def prefixes : Nat → RawPrefixes → List Byte → RawPrefixes × List Byte
  | 0, reversed, input => (reversed.reverse, input)
  | _ + 1, reversed, [] => (reversed.reverse, [])
  | fuel + 1, reversed, value :: rest =>
      match rawPrefix value with
      | some item => prefixes fuel (item :: reversed) rest
      | none => (reversed.reverse, value :: rest)

def widthOfBit (bit : Nat) : Width :=
  if bit % 2 = 0 then .byte else .word

def aluOperation (extension : Nat) : AluOperation :=
  match extension % 8 with
  | 0 => .add | 1 => .or | 2 => .adc | 3 => .sbb
  | 4 => .and | 5 => .sub | 6 => .xor | _ => .cmp

def rmRegister (width : Width) (input : List Byte) :
    Except DecodeError (Operand width × Operand width × List Byte) := do
  let ((code, rm), rest) ← modRM width input
  return (rm, .reg (register width code), rest)

def aluRegular (opcode : Nat) : Parser Instruction := fun input => do
  let operation := aluOperation (opcode / 8)
  let width := widthOfBit opcode
  if opcode % 8 < 4 then
    let (rm, reg, rest) ← rmRegister width input
    if opcode % 4 < 2 then return (.alu operation width rm (.operand reg), rest)
    else return (.alu operation width reg (.operand rm), rest)
  else
    let (value, rest) ← immediate width input
    return (.alu operation width (.reg (accumulator width)) (.immediate value), rest)

def aluImmediate (opcode : Nat) : Parser Instruction := fun input => do
  let width := widthOfBit opcode
  let ((extension, rm), rest) ← modRM width input
  if (opcode = 130 || opcode = 131) &&
      (extension = 1 || extension = 4 || extension = 6) then
    throw (.notDocumented "8086 Table 4-13: 82/83 logical extensions 1/4/6 are not used")
  else
    let operation := aluOperation extension
    match width, rm with
    | .byte, rm =>
        let (value, next) ← byte rest
        return (.alu operation .byte rm (.immediate value), next)
    | .word, rm =>
        if opcode = 131 then
          let (value, next) ← byte rest
          return (.alu operation .word rm (.immediate (signedByte value)), next)
        else
          let (value, next) ← word rest
          return (.alu operation .word rm (.immediate value), next)

def movRegular (opcode : Nat) : Parser Instruction := fun input => do
  let width := widthOfBit opcode
  let (rm, reg, rest) ← rmRegister width input
  if opcode % 4 < 2 then return (.mov width rm (.operand reg), rest)
  else return (.mov width reg (.operand rm), rest)

def movRegisterImmediate (opcode : Nat) : Parser Instruction := fun input => do
  let width := if opcode < 184 then Width.byte else Width.word
  let (value, rest) ← immediate width input
  return (.mov width (.reg (register width (opcode % 8))) (.immediate value), rest)

def movRMImmediate (opcode : Nat) : Parser Instruction := fun input => do
  let width := widthOfBit opcode
  let ((extension, rm), rest) ← modRM width input
  if extension ≠ 0 then throw (.notDocumented "C6/C7 extensions other than 0 are not used")
  let (value, next) ← immediate width rest
  return (.mov width rm (.immediate value), next)

def movAccumulatorMemory (opcode : Nat) : Parser Instruction := fun input => do
  let width := widthOfBit opcode
  let (offset, rest) ← word input
  let memory : Operand width := .mem ⟨.direct, offset, .word⟩
  let acc : Operand width := .reg (accumulator width)
  if opcode < 162 then return (.mov width acc (.operand memory), rest)
  else return (.mov width memory (.operand acc), rest)

def testRM (opcode : Nat) : Parser Instruction := fun input => do
  let width := widthOfBit opcode
  let (rm, reg, rest) ← rmRegister width input
  return (.test width rm (.operand reg), rest)

def testAccumulator (opcode : Nat) : Parser Instruction := fun input => do
  let width := widthOfBit opcode
  let (value, rest) ← immediate width input
  return (.test width (.reg (accumulator width)) (.immediate value), rest)

def testImmediate (opcode : Nat) : Parser Instruction := fun input => do
  let width := widthOfBit opcode
  let ((extension, rm), rest) ← modRM width input
  if extension = 1 then throw (.notDocumented "F6/F7 extension 1 is not used")
  if extension ≠ 0 then throw (.pendingDocumented "F6/F7 unary/multiply/divide batch pending")
  let (value, next) ← immediate width rest
  return (.test width rm (.immediate value), next)

def exchangeRM (opcode : Nat) : Parser Instruction := fun input => do
  let width := widthOfBit opcode
  let (rm, reg, rest) ← rmRegister width input
  return (.xchg width rm reg, rest)

def instruction : Parser Instruction := fun input => do
  let (encoded, rest) ← byte input
  let opcode := encoded.toNat
  if opcode < 64 && opcode % 8 < 6 then aluRegular opcode rest
  else if 128 ≤ opcode && opcode ≤ 131 then aluImmediate opcode rest
  else if 136 ≤ opcode && opcode ≤ 139 then movRegular opcode rest
  else if 176 ≤ opcode && opcode ≤ 191 then movRegisterImmediate opcode rest
  else if opcode = 198 || opcode = 199 then movRMImmediate opcode rest
  else if 160 ≤ opcode && opcode ≤ 163 then movAccumulatorMemory opcode rest
  else if opcode = 132 || opcode = 133 then testRM opcode rest
  else if opcode = 168 || opcode = 169 then testAccumulator opcode rest
  else if opcode = 246 || opcode = 247 then testImmediate opcode rest
  else if opcode = 134 || opcode = 135 then exchangeRM opcode rest
  else if 144 ≤ opcode && opcode ≤ 151 then
    return (.xchg .word (.reg .ax) (.reg (reg16 (opcode % 8))), rest)
  else if opcode = 15 || (96 ≤ opcode && opcode ≤ 111) ||
      opcode = 192 || opcode = 193 || opcode = 200 || opcode = 201 ||
      opcode = 214 || opcode = 241 then
    throw (.notDocumented "1979 Table 4-13 opcode marked not used")
  else
    throw (.pendingDocumented "documented family or form requires later decoder batch")

end Decode

def decode (input : List Byte) : DecodeResult := do
  let (raw, body) := Decode.prefixes input.length [] input
  let (decoded, remaining) ← Decode.instruction body
  return {
    rawPrefixes := raw
    prefixAssessment := assessPrefixes raw
    instruction := decoded
    length := input.length - remaining.length
    remaining := remaining
  }

end SectorLisp.Intel8086

