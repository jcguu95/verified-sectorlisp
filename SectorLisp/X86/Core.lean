import SectorLisp.X86.ForwardBytes
import SectorLisp.X86.ByteAlu
import SectorLisp.X86.Binary

namespace SectorLisp.X86

/-- Architectural encoding, not source-level labels. -/
def regOfCode (code : Nat) : Reg :=
  match code % 8 with
  | 0 => .ax | 1 => .cx | 2 => .dx | 3 => .bx
  | 4 => .sp | 5 => .bp | 6 => .si | _ => .di

structure EffectiveAddress where
  base : Option Reg
  index : Option Reg
  displacement : Word
  segment : Segment
  deriving DecidableEq, Repr

inductive Operand where
  | reg (r : Reg)
  | memory (ea : EffectiveAddress)
  deriving DecidableEq, Repr

inductive AluOperation where
  | add | sub | cmp
  deriving DecidableEq, Repr

inductive Condition where
  | below | belowOrEqual | above | equal | notEqual | sign | notSign
  deriving DecidableEq, Repr

inductive ByteOperand where
  | reg (r : ByteReg)
  | immediate (value : Byte)
  deriving DecidableEq, Repr

def readByteOperand (st : State) : ByteOperand → Byte
  | .reg r => readByteReg st r
  | .immediate value => value

inductive Instruction where
  | xchgReg (a b : Reg)
  | mov (destination source : Operand)
  | lea (destination : Reg) (ea : EffectiveAddress)
  | push (source : Operand)
  | pop (destination : Reg)
  | callRelative (displacement : Word)
  | ret
  | repMovsb
  | aluByte (operation : ByteAluOperation) (destination : ByteReg) (source : ByteOperand)
  | alu (operation : AluOperation) (destination source : Operand)
  | branch (condition : Condition) (displacement : Word)
  deriving DecidableEq, Repr

def effectiveOffset (st : State) (ea : EffectiveAddress) : Word :=
  (ea.base.map st.regs).getD 0 + (ea.index.map st.regs).getD 0 + ea.displacement

def readOperand (st : State) : Operand → Word
  | .reg r => st.regs r
  | .memory ea => loadWord st ea.segment (effectiveOffset st ea)

def writeOperand (st : State) : Operand → Word → State
  | .reg r, value => setReg st r value
  | .memory ea, value => storeWord st ea.segment (effectiveOffset st ea) value

/-- Sixteen-bit r/m addressing; BP forms default to SS, others to DS. -/
def eaOfCode (code : Nat) (displacement : Word) (direct : Bool) : EffectiveAddress :=
  if direct then ⟨none, none, displacement, .ds⟩ else
  match code % 8 with
  | 0 => ⟨some .bx, some .si, displacement, .ds⟩
  | 1 => ⟨some .bx, some .di, displacement, .ds⟩
  | 2 => ⟨some .bp, some .si, displacement, .ss⟩
  | 3 => ⟨some .bp, some .di, displacement, .ss⟩
  | 4 => ⟨some .si, none, displacement, .ds⟩
  | 5 => ⟨some .di, none, displacement, .ds⟩
  | 6 => ⟨some .bp, none, displacement, .ss⟩
  | _ => ⟨some .bx, none, displacement, .ds⟩

def signedByte (b : Nat) : Word := BitVec.ofNat 16 (if b < 128 then b else b + 65280)

/-- Returned count is the displacement bytes after the ModR/M byte. -/
def decodeRM (modrm : Nat) (tail : List Nat) : Option (Operand × Nat) :=
  if modrm ≥ 256 then none else
  match modrm / 64 with
  | 0 => if modrm % 8 = 6 then
      match tail with
      | lo :: hi :: _ => some (.memory (eaOfCode 6 (BitVec.ofNat 16 (lo + 256 * hi)) true), 2)
      | _ => none
    else some (.memory (eaOfCode modrm 0 false), 0)
  | 1 => match tail with
      | b :: _ => some (.memory (eaOfCode modrm (signedByte b) false), 1)
      | _ => none
  | 2 => match tail with
      | lo :: hi :: _ => some (.memory (eaOfCode modrm (BitVec.ofNat 16 (lo + 256 * hi)) false), 2)
      | _ => none
  | _ => some (.reg (regOfCode modrm), 0)

def decodeWordAlu (operation : AluOperation) (direction : Bool)
    (modrm : Nat) (tail : List Nat) : Option (Instruction × Nat) := do
  let (rm, extra) ← decodeRM modrm tail
  let reg := Operand.reg (regOfCode (modrm / 8))
  pure (.alu operation (if direction then reg else rm) (if direction then rm else reg), 2 + extra)

def conditionOfOpcode : Nat → Option Condition
  | 0x72 => some .below | 0x76 => some .belowOrEqual | 0x77 => some .above
  | 0x74 => some .equal | 0x75 => some .notEqual
  | 0x78 => some .sign | 0x79 => some .notSign | _ => none

/-- Decoder for the actual Cons/GC transfer, stack, arithmetic and branch forms.
Other opcodes remain unsupported until their own semantics are supplied. -/
def decode (bytes : List Nat) : Option (Instruction × Nat) :=
  match bytes with
  | 0x87 :: m :: _ => if m < 256 ∧ m / 64 = 3 then
      some (.xchgReg (regOfCode (m / 8)) (regOfCode m), 2) else none
  | 0x89 :: m :: tail => do
      let (destination, extra) ← decodeRM m tail
      pure (.mov destination (.reg (regOfCode (m / 8))), 2 + extra)
  | 0x8b :: m :: tail => do
      let (source, extra) ← decodeRM m tail
      pure (.mov (.reg (regOfCode (m / 8))) source, 2 + extra)
  | 0x8d :: m :: tail => do
      let (source, extra) ← decodeRM m tail
      match source with
      | .memory ea => pure (.lea (regOfCode (m / 8)) ea, 2 + extra)
      | .reg _ => none
  | 0x39 :: m :: tail => decodeWordAlu .cmp false m tail
  | 0x3b :: m :: tail => decodeWordAlu .cmp true m tail
  | 0x29 :: m :: tail => decodeWordAlu .sub false m tail
  | 0x2b :: m :: tail => decodeWordAlu .sub true m tail
  | 0x01 :: m :: tail => decodeWordAlu .add false m tail
  | 0x03 :: m :: tail => decodeWordAlu .add true m tail
  | 0xff :: m :: tail => if m / 8 % 8 = 6 then do
      let (source, extra) ← decodeRM m tail
      pure (.push source, 2 + extra)
      else none
  | 0xe8 :: lo :: hi :: _ => some (.callRelative (BitVec.ofNat 16 (lo + 256 * hi)), 3)
  | 0xc3 :: _ => some (.ret, 1)
  | 0xf3 :: 0xa4 :: _ => some (.repMovsb, 2)
  | 0x00 :: m :: _ => if m < 256 ∧ m / 64 = 3 then
      some (.aluByte .add (byteRegOfCode m) (.reg (byteRegOfCode (m / 8))), 2) else none
  | 0x3c :: value :: _ => some (.aluByte .cmp .al (.immediate (BitVec.ofNat 8 value)), 2)
  | op :: displacement :: _ => if (conditionOfOpcode op).isSome then do
      let condition ← conditionOfOpcode op
      pure (.branch condition (signedByte displacement), 2)
      else if 0x90 ≤ op ∧ op ≤ 0x97 then some (.xchgReg .ax (regOfCode op), 1)
      else if 0x50 ≤ op ∧ op ≤ 0x57 then some (.push (.reg (regOfCode op)), 1)
      else if 0x58 ≤ op ∧ op ≤ 0x5f then some (.pop (regOfCode op), 1)
      else none
  | op :: _ => if 0x90 ≤ op ∧ op ≤ 0x97 then some (.xchgReg .ax (regOfCode op), 1)
      else if 0x50 ≤ op ∧ op ≤ 0x57 then some (.push (.reg (regOfCode op)), 1)
      else if 0x58 ≤ op ∧ op ≤ 0x5f then some (.pop (regOfCode op), 1)
      else none
  | [] => none

def conditionHolds (flags : Flags) : Condition → Bool
  | .below => flags.carry
  | .belowOrEqual => flags.carry || flags.zero
  | .above => !(flags.carry || flags.zero)
  | .equal => flags.zero
  | .notEqual => !flags.zero
  | .sign => flags.sign
  | .notSign => !flags.sign

def aluResult (operation : AluOperation) (x y : Word) : Word :=
  match operation with
  | .add => x + y
  | .sub | .cmp => x - y

/-- PF is even parity of the result's low eight bits. -/
def evenParity (value : Word) : Bool :=
  ((List.range 8).filter (fun i => value.toNat / 2^i % 2 == 1)).length % 2 == 0

/-- Defined flags for 16-bit ADD/SUB/CMP; no undefined flag is assigned a value. -/
def aluFlags (operation : AluOperation) (x y : Word) (old : Flags) : Flags :=
  let result := aluResult operation x y
  let sx := decide (32768 ≤ x.toNat)
  let sy := decide (32768 ≤ y.toNat)
  let sr := decide (32768 ≤ result.toNat)
  {old with
    carry := match operation with
      | .add => decide (65536 ≤ x.toNat + y.toNat)
      | .sub | .cmp => decide (x.toNat < y.toNat)
    parity := evenParity result
    auxiliary := match operation with
      | .add => decide (16 ≤ x.toNat % 16 + y.toNat % 16)
      | .sub | .cmp => decide (x.toNat % 16 < y.toNat % 16)
    zero := result == 0
    sign := sr
    overflow := match operation with
      | .add => (sx == sy) && (sr != sx)
      | .sub | .cmp => (sx != sy) && (sr != sx)}

def setFlags (st : State) (flags : Flags) : State := {st with flags := flags}

/-- Whether the architectural instruction leaves flags unchanged. -/
def PreservesFlags : Instruction → Prop
  | .alu _ _ _ | .aluByte _ _ _ => False
  | _ => True

/-- The decoded instruction's architectural action. Arithmetic updates its six
status flags. PUSH SP uses the original 8086 decremented value. -/
def execute (instruction : Instruction) (length : Nat) (st : State) : State :=
  let next := setIp st (st.ip + BitVec.ofNat 16 length)
  match instruction with
  | .xchgReg a b => setReg (setReg next a (st.regs b)) b (st.regs a)
  | .mov destination source => writeOperand next destination (readOperand st source)
  | .lea destination ea => setReg next destination (effectiveOffset st ea)
  | .push source =>
      let sp := st.regs .sp - 2
      let value := if source = .reg .sp then sp else readOperand st source
      storeWord (setReg next .sp sp) .ss sp value
  | .pop destination =>
      setReg (setReg next .sp (st.regs .sp + 2)) destination (loadWord st .ss (st.regs .sp))
  | .callRelative displacement =>
      let pushed := storeWord (setReg next .sp (st.regs .sp - 2)) .ss (st.regs .sp - 2) next.ip
      setIp pushed (next.ip + displacement)
  | .ret => setIp (setReg st .sp (st.regs .sp + 2)) (loadWord st .ss (st.regs .sp))
  | .repMovsb => repMovsbData next
  | .aluByte operation destination source => byteAluData next operation destination (readByteOperand st source)
  | .alu operation destination source =>
      let x := readOperand st destination
      let y := readOperand st source
      let changed := if operation = .cmp then next
        else writeOperand next destination (aluResult operation x y)
      setFlags changed (aluFlags operation x y st.flags)
  | .branch condition displacement =>
      if conditionHolds st.flags condition then setIp next (next.ip + displacement) else next

/-- Instruction fetch uses CS:IP; decoder reads only the bytes it consumes.
Read-ahead is a mathematical lookup and not an added hardware memory event. -/
def fetch (st : State) : List Nat :=
  (List.range 6).map fun i => (st.memory (physical (st.segments .cs) (st.ip + BitVec.ofNat 16 i))).toNat

def step (st : State) : Option State := do
  let (instruction, length) ← decode (fetch st)
  pure (execute instruction length st)

inductive Steps : Nat → State → State → Prop where
  | zero (st) : Steps 0 st st
  | succ {n st next final} : step st = some next → Steps n next final → Steps (n + 1) st final

theorem execute_flags (instruction : Instruction) (length : Nat) (st : State)
    (safe : PreservesFlags instruction) :
    (execute instruction length st).flags = st.flags := by
  cases instruction with
  | mov destination source => cases destination <;> rfl
  | push source => rfl
  | xchgReg a b => rfl
  | lea destination ea => rfl
  | pop destination => rfl
  | callRelative displacement => rfl
  | ret => rfl
  | repMovsb => exact repMovsbData_flags _
  | aluByte operation destination source => exact False.elim safe
  | alu operation destination source => exact False.elim safe
  | branch condition displacement => simp only [execute]; split <;> rfl

theorem cmp_carry (x y : Word) (flags : Flags) :
    (aluFlags .cmp x y flags).carry = true ↔ x.toNat < y.toNat := by
  simp [aluFlags]

theorem cmp_registers (st : State) (destination source : Operand) (length : Nat) :
    (execute (.alu .cmp destination source) length st).regs = st.regs := rfl

theorem cmp_memory (st : State) (destination source : Operand) (length : Nat) :
    (execute (.alu .cmp destination source) length st).memory = st.memory := rfl

theorem alu_control_flags (operation : AluOperation) (x y : Word) (flags : Flags) :
    (aluFlags operation x y flags).direction = flags.direction ∧
    (aluFlags operation x y flags).interrupt = flags.interrupt ∧
    (aluFlags operation x y flags).trap = flags.trap := ⟨rfl, rfl, rfl⟩

theorem cons_decode_0 : decode (Binary.bytes.drop 240) = some (.xchgReg .di .cx, 2) := by decide

theorem cons_decode_1 : decode (Binary.bytes.drop 242) =
    some (.mov (.memory ⟨some .di, none, 0, .ds⟩) (.reg .cx), 2) := by decide

theorem cons_decode_2 : decode (Binary.bytes.drop 244) =
    some (.mov (.memory ⟨some .bx, some .di, 0, .ds⟩) (.reg .ax), 2) := by decide

theorem cons_decode_3 : decode (Binary.bytes.drop 246) =
    some (.lea .cx ⟨some .di, none, 4, .ds⟩, 3) := by decide

theorem cons_decode_4 : decode (Binary.bytes.drop 249) = some (.xchgReg .ax .di, 1) := by decide

theorem cons_decode_5 : decode (Binary.bytes.drop 250) = some (.ret, 1) := by decide

/-- Exact decoded windows from the fixed GC machine bytes, including overlap-safe fetching. -/
theorem gc_decode_cmp : decode (Binary.bytes.drop 304) = some (.alu .cmp (.reg .di) (.reg .dx), 2) := by decide
theorem gc_decode_jb : decode (Binary.bytes.drop 306) = some (.branch .below (signedByte 0xc5), 2) := by decide
theorem gc_decode_push_cdr : decode (Binary.bytes.drop 308) = some (.push (.memory ⟨some .bx, some .di, 0, .ds⟩), 2) := by decide
theorem gc_decode_car : decode (Binary.bytes.drop 310) = some (.mov (.reg .di) (.memory ⟨some .di, none, 0, .ds⟩), 2) := by decide
theorem gc_decode_call_car : decode (Binary.bytes.drop 312) = some (.callRelative (BitVec.ofNat 16 0xfff5), 3) := by decide
theorem gc_decode_pop_cdr : decode (Binary.bytes.drop 315) = some (.pop .di, 1) := by decide
theorem gc_decode_push_car : decode (Binary.bytes.drop 316) = some (.push (.reg .ax), 1) := by decide
theorem gc_decode_call_cdr : decode (Binary.bytes.drop 317) = some (.callRelative (BitVec.ofNat 16 0xfff0), 3) := by decide
theorem gc_decode_pop_car : decode (Binary.bytes.drop 320) = some (.pop .di, 1) := by decide
theorem gc_decode_cons : decode (Binary.bytes.drop 321) = some (.callRelative (BitVec.ofNat 16 0xffac), 3) := by decide
theorem gc_decode_sub : decode (Binary.bytes.drop 324) = some (.alu .sub (.reg .ax) (.reg .si), 2) := by decide
theorem gc_decode_add : decode (Binary.bytes.drop 326) = some (.alu .add (.reg .ax) (.reg .dx), 2) := by decide
theorem gc_decode_ret : decode (Binary.bytes.drop 328) = some (.ret, 1) := by decide

end SectorLisp.X86

#print axioms SectorLisp.X86.execute_flags
#print axioms SectorLisp.X86.cons_decode_0
#print axioms SectorLisp.X86.cons_decode_1
#print axioms SectorLisp.X86.cons_decode_2
#print axioms SectorLisp.X86.cons_decode_3
#print axioms SectorLisp.X86.cons_decode_4
#print axioms SectorLisp.X86.cons_decode_5

#print axioms SectorLisp.X86.cmp_carry
#print axioms SectorLisp.X86.cmp_registers
#print axioms SectorLisp.X86.cmp_memory
#print axioms SectorLisp.X86.alu_control_flags
#print axioms SectorLisp.X86.gc_decode_cmp
#print axioms SectorLisp.X86.gc_decode_jb
#print axioms SectorLisp.X86.gc_decode_push_cdr
#print axioms SectorLisp.X86.gc_decode_car
#print axioms SectorLisp.X86.gc_decode_call_car
#print axioms SectorLisp.X86.gc_decode_pop_cdr
#print axioms SectorLisp.X86.gc_decode_push_car
#print axioms SectorLisp.X86.gc_decode_call_cdr
#print axioms SectorLisp.X86.gc_decode_pop_car
#print axioms SectorLisp.X86.gc_decode_cons
#print axioms SectorLisp.X86.gc_decode_sub
#print axioms SectorLisp.X86.gc_decode_add
#print axioms SectorLisp.X86.gc_decode_ret
