import SectorLisp.X86.State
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

inductive Instruction where
  | xchgReg (a b : Reg)
  | mov (destination source : Operand)
  | lea (destination : Reg) (ea : EffectiveAddress)
  | push (source : Operand)
  | pop (destination : Reg)
  | callRelative (displacement : Word)
  | ret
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

/-- Decoder subset used first for the actual Cons and stack/call machinery.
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
  | 0xe8 :: lo :: hi :: _ => some (.callRelative (BitVec.ofNat 16 (lo + 256 * hi)), 3)
  | 0xc3 :: _ => some (.ret, 1)
  | op :: _ => if 0x90 ≤ op ∧ op ≤ 0x97 then some (.xchgReg .ax (regOfCode op), 1)
      else if 0x50 ≤ op ∧ op ≤ 0x57 then some (.push (.reg (regOfCode op)), 1)
      else if 0x58 ≤ op ∧ op ≤ 0x5f then some (.pop (regOfCode op), 1)
      else none
  | [] => none

/-- The decoded instruction's architectural action. All currently supported
instructions preserve flags. PUSH SP uses the original 8086 decremented value. -/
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

theorem execute_flags (instruction : Instruction) (length : Nat) (st : State) :
    (execute instruction length st).flags = st.flags := by
  cases instruction with
  | mov destination source => cases destination <;> rfl
  | push source => rfl
  | xchgReg a b => rfl
  | lea destination ea => rfl
  | pop destination => rfl
  | callRelative displacement => rfl
  | ret => rfl

theorem cons_decode_0 : decode (Binary.bytes.drop 240) = some (.xchgReg .di .cx, 2) := by decide

theorem cons_decode_1 : decode (Binary.bytes.drop 242) =
    some (.mov (.memory ⟨some .di, none, 0, .ds⟩) (.reg .cx), 2) := by decide

theorem cons_decode_2 : decode (Binary.bytes.drop 244) =
    some (.mov (.memory ⟨some .bx, some .di, 0, .ds⟩) (.reg .ax), 2) := by decide

theorem cons_decode_3 : decode (Binary.bytes.drop 246) =
    some (.lea .cx ⟨some .di, none, 4, .ds⟩, 3) := by decide

theorem cons_decode_4 : decode (Binary.bytes.drop 249) = some (.xchgReg .ax .di, 1) := by decide

theorem cons_decode_5 : decode (Binary.bytes.drop 250) = some (.ret, 1) := by decide

end SectorLisp.X86

#print axioms SectorLisp.X86.execute_flags
#print axioms SectorLisp.X86.cons_decode_0
#print axioms SectorLisp.X86.cons_decode_1
#print axioms SectorLisp.X86.cons_decode_2
#print axioms SectorLisp.X86.cons_decode_3
#print axioms SectorLisp.X86.cons_decode_4
#print axioms SectorLisp.X86.cons_decode_5
