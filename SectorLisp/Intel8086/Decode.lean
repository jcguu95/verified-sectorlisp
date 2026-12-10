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

def firstBatchInstruction : Parser Instruction := fun input => do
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

/- Second batch follows documented Table 4-12 register/memory forms.
For FF /0,/1,/6 and C6/C7, Table 4-13's MEM abbreviation is recorded
as a form discrepancy; Table 4-12 explicitly supplies the general ModR/M
encoding. No modern opcode or exception rule is imported. -/
def segmentRegister (code : Nat) : Segment :=
  match code with
  | 0 => .es | 1 => .cs | 2 => .ss | _ => .ds

def moveSegment (opcode : Nat) : Parser Instruction := fun input => do
  let ((code, rm), rest) ← modRM .word input
  if code ≥ 4 then throw (.notDocumented "8C/8E high REG bit is not used")
  if opcode = 140 then return (.movFromSegment rm (segmentRegister code), rest)
  else return (.movToSegment (segmentRegister code) rm, rest)

def addressLoad (opcode : Nat) : Parser Instruction := fun input => do
  let ((code, rm), rest) ← modRM .word input
  match rm with
  | .reg _ => throw (.invalidForm "LEA/LDS/LES require a memory addressing form")
  | .mem address =>
      if opcode = 141 then return (.lea (reg16 code) address, rest)
      else if opcode = 196 then return (.les (reg16 code) address, rest)
      else return (.lds (reg16 code) address, rest)

def popRM : Parser Instruction := fun input => do
  let ((extension, rm), rest) ← modRM .word input
  if extension ≠ 0 then throw (.notDocumented "8F extensions other than 0 are not used")
  return (.pop rm, rest)

def unaryMultiply (opcode : Nat) : Parser Instruction := fun input => do
  let width := widthOfBit opcode
  let ((extension, rm), rest) ← modRM width input
  if extension = 0 then
    let (value, next) ← immediate width rest
    return (.test width rm (.immediate value), next)
  else if extension = 1 then
    throw (.notDocumented "F6/F7 extension 1 is not used")
  else
    match extension with
    | 2 => return (.unary .not width rm, rest)
    | 3 => return (.unary .neg width rm, rest)
    | 4 => return (.multiplyDivide .mul width rm, rest)
    | 5 => return (.multiplyDivide .imul width rm, rest)
    | 6 => return (.multiplyDivide .div width rm, rest)
    | _ => return (.multiplyDivide .idiv width rm, rest)

def shiftRotate (opcode : Nat) : Parser Instruction := fun input => do
  let width := widthOfBit opcode
  let ((extension, rm), rest) ← modRM width input
  if extension = 6 then throw (.notDocumented "D0..D3 extension 6 is not used")
  let operation :=
    match extension with
    | 0 => ShiftRotateOperation.rol | 1 => .ror | 2 => .rcl | 3 => .rcr
    | 4 => .shl | 5 => .shr | _ => .sar
  let count := if opcode < 210 then ShiftCount.one else ShiftCount.cl
  return (.shiftRotate operation width rm count, rest)

def byteIncDec : Parser Instruction := fun input => do
  let ((extension, rm), rest) ← modRM .byte input
  if extension > 1 then throw (.notDocumented "FE extensions 2..7 are not used")
  return (.unary (if extension = 0 then .inc else .dec) .byte rm, rest)

def wordStackControl : Parser Instruction := fun input => do
  let ((extension, rm), rest) ← modRM .word input
  match extension with
  | 0 => return (.unary .inc .word rm, rest)
  | 1 => return (.unary .dec .word rm, rest)
  | 2 => return (.callNear (.indirect rm), rest)
  | 3 =>
      match rm with
      | .reg _ => throw (.invalidForm "far indirect CALL requires memory")
      | .mem address => return (.callFar (.indirect address), rest)
  | 4 => return (.jumpNear (.indirect rm), rest)
  | 5 =>
      match rm with
      | .reg _ => throw (.invalidForm "far indirect JMP requires memory")
      | .mem address => return (.jumpFar (.indirect address), rest)
  | 6 => return (.push rm, rest)
  | _ => throw (.notDocumented "FF extension 7 is not used")

def fixedAdjust (opcode : Nat) : Option AdjustOperation :=
  match opcode with
  | 39 => some .daa | 47 => some .das | 55 => some .aaa
  | 63 => some .aas | 152 => some .cbw | 153 => some .cwd
  | _ => none

def decimalAdjust (opcode : Nat) : Parser Instruction := fun input => do
  let (base, rest) ← byte input
  if base.toNat ≠ 10 then
    throw (.notDocumented "1979 documents AAM/AAD only with second byte 0A")
  return (.adjust (if opcode = 212 then .aam else .aad), rest)

def secondBatchInstruction : Parser Instruction := fun input => do
  let (encoded, rest) ← byte input
  let opcode := encoded.toNat
  if opcode = 140 || opcode = 142 then moveSegment opcode rest
  else if opcode = 141 || opcode = 196 || opcode = 197 then addressLoad opcode rest
  else if opcode = 143 then popRM rest
  else if 64 ≤ opcode && opcode ≤ 79 then
    return (.unary (if opcode < 72 then .inc else .dec) .word
      (.reg (reg16 (opcode % 8))), rest)
  else if 80 ≤ opcode && opcode ≤ 95 then
    if opcode < 88 then return (.push (.reg (reg16 (opcode % 8))), rest)
    else return (.pop (.reg (reg16 (opcode % 8))), rest)
  else if opcode = 6 then return (.pushSegment .es, rest)
  else if opcode = 14 then return (.pushSegment .cs, rest)
  else if opcode = 22 then return (.pushSegment .ss, rest)
  else if opcode = 30 then return (.pushSegment .ds, rest)
  else if opcode = 7 then return (.popSegment .es, rest)
  else if opcode = 23 then return (.popSegment .ss, rest)
  else if opcode = 31 then return (.popSegment .ds, rest)
  else if opcode = 246 || opcode = 247 then unaryMultiply opcode rest
  else if 208 ≤ opcode && opcode ≤ 211 then shiftRotate opcode rest
  else if opcode = 254 then byteIncDec rest
  else if opcode = 255 then wordStackControl rest
  else if opcode = 212 || opcode = 213 then decimalAdjust opcode rest
  else
    match fixedAdjust opcode with
    | some operation => return (.adjust operation, rest)
    | none => firstBatchInstruction input

/- Complete remaining documented first-byte families. ESC register mode
retains an external three-bit code, never a CPU register value. -/
def condition (code : Nat) : Condition :=
  match code % 16 with
  | 0 => .o | 1 => .no | 2 => .b | 3 => .ae
  | 4 => .e | 5 => .ne | 6 => .be | 7 => .a
  | 8 => .s | 9 => .ns | 10 => .p | 11 => .np
  | 12 => .l | 13 => .ge | 14 => .le | _ => .g

def relativeControl (opcode : Nat) : Parser Instruction := fun input => do
  if opcode = 235 then
    let (displacement, rest) ← byte input
    return (.jumpNear (.relative (signedByte displacement)), rest)
  else
    let (displacement, rest) ← word input
    if opcode = 232 then return (.callNear (.relative displacement), rest)
    else return (.jumpNear (.relative displacement), rest)

def farControl (opcode : Nat) : Parser Instruction := fun input => do
  let (offset, next) ← word input
  let (segment, rest) ← word next
  if opcode = 154 then return (.callFar (.immediate offset segment), rest)
  else return (.jumpFar (.immediate offset segment), rest)

def returnControl (opcode : Nat) : Parser Instruction := fun input => do
  let (adjustment, rest) ←
    if opcode = 194 || opcode = 202 then word input
    else pure (0, input)
  if opcode < 200 then return (.returnNear adjustment, rest)
  else return (.returnFar adjustment, rest)

def portControl (opcode : Nat) : Parser Instruction := fun input => do
  let width := widthOfBit opcode
  let (port, rest) ←
    if opcode < 236 then do
      let (number, rest) ← byte input
      pure (Port.immediate number, rest)
    else pure (Port.dx, input)
  if opcode = 228 || opcode = 229 || opcode = 236 || opcode = 237 then
    return (.input width port, rest)
  else return (.output width port, rest)

def stringOperation (opcode : Nat) : StringOperation :=
  if opcode < 166 then .movs
  else if opcode < 168 then .cmps
  else if opcode < 172 then .stos
  else if opcode < 174 then .lods
  else .scas

def flagOperation (opcode : Nat) : FlagOperation :=
  match opcode with
  | 156 => .pushf | 157 => .popf | 158 => .sahf | 159 => .lahf
  | 245 => .cmc | 248 => .clc | 249 => .stc | 250 => .cli
  | 251 => .sti | 252 => .cld | _ => .std

def externalRegisterCode (register : Reg) : Fin 8 :=
  match register with
  | .ax => ⟨0, by decide⟩ | .cx => ⟨1, by decide⟩
  | .dx => ⟨2, by decide⟩ | .bx => ⟨3, by decide⟩
  | .sp => ⟨4, by decide⟩ | .bp => ⟨5, by decide⟩
  | .si => ⟨6, by decide⟩ | .di => ⟨7, by decide⟩

def escapeControl (opcode : Nat) : Parser Instruction := fun input => do
  let ((extension, operand), rest) ← modRM .word input
  let operation : Fin 64 :=
    ⟨((opcode % 8) * 8 + extension) % 64, Nat.mod_lt _ (by decide)⟩
  let external : EscapeOperand :=
    match operand with
    | .mem address => .memory address
    | .reg register => .registerCode (externalRegisterCode register)
  return (.escape operation external, rest)

def instruction : Parser Instruction := fun input => do
  let (encoded, rest) ← byte input
  let opcode := encoded.toNat
  if 112 ≤ opcode && opcode ≤ 127 then
    let (displacement, next) ← byte rest
    return (.conditionalJump (condition opcode) displacement, next)
  else if 224 ≤ opcode && opcode ≤ 227 then
    let (displacement, next) ← byte rest
    let test := match opcode with
      | 224 => LoopCondition.ne | 225 => .e | 226 => .always | _ => .cxZero
    return (.loop test displacement, next)
  else if opcode = 232 || opcode = 233 || opcode = 235 then relativeControl opcode rest
  else if opcode = 154 || opcode = 234 then farControl opcode rest
  else if opcode = 194 || opcode = 195 || opcode = 202 || opcode = 203 then
    returnControl opcode rest
  else if (228 ≤ opcode && opcode ≤ 231) || (236 ≤ opcode && opcode ≤ 239) then
    portControl opcode rest
  else if (164 ≤ opcode && opcode ≤ 167) || (170 ≤ opcode && opcode ≤ 175) then
    return (.string (stringOperation opcode) (widthOfBit opcode), rest)
  else if (156 ≤ opcode && opcode ≤ 159) || opcode = 245 ||
      (248 ≤ opcode && opcode ≤ 253) then
    return (.flags (flagOperation opcode), rest)
  else if opcode = 204 then return (.interrupt 3, rest)
  else if opcode = 205 then
    let (vector, next) ← byte rest
    return (.interrupt vector, next)
  else if opcode = 206 then return (.into, rest)
  else if opcode = 207 then return (.iret, rest)
  else if opcode = 244 then return (.halt, rest)
  else if opcode = 155 then return (.wait, rest)
  else if opcode = 215 then return (.xlat, rest)
  else if 216 ≤ opcode && opcode ≤ 223 then escapeControl opcode rest
  else secondBatchInstruction input

end Decode

def decode (input : List Byte) : DecodeResult := do
  let (raw, body) := Decode.prefixes input.length [] input
  let (decoded, remaining) ← Decode.instruction body
  if valid : decoded.WellFormed then
    return {
      rawPrefixes := raw
      prefixAssessment := assessPrefixes raw
      instruction := decoded
      formValid := valid
      length := input.length - remaining.length
      remaining := remaining
    }
  else
    throw (.invalidForm "instruction form violates documented operand restrictions")

/-- Intrinsic form validity only, not manual decoding soundness/completeness. -/
theorem decode_success_wellFormed (input : List Byte) (result : Decoded)
    (_success : decode input = .ok result) : result.instruction.WellFormed :=
  result.formValid

end SectorLisp.Intel8086

