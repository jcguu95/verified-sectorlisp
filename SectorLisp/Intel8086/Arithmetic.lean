import SectorLisp.Intel8086.State
import SectorLisp.Intel8086.Operand
import SectorLisp.Intel8086.Instruction

namespace SectorLisp.Intel8086.Arithmetic

/-- Intel1979 PDF58/59, printed2-35/36. This kernel has no decoder,
IP advancement, memory access or environment transition. Both instructions
use the OLD carry flag as their carry/borrow input and define all six status
flags. No undefined flag choice is needed for ADC or SBB. -/
inductive CarryOperation where
  | adc | sbb
  deriving DecidableEq, Repr

def modulus (width : Width) : Nat := 2 ^ width.bits

def signedValue (width : Width) (value : Value width) : Int :=
  if value.toNat < modulus width / 2 then (value.toNat : Int)
  else (value.toNat : Int) - (modulus width : Int)

def carryResultNat (width : Width) (operation : CarryOperation)
    (left right : Value width) (carry : Bool) : Nat :=
  match operation with
  | .adc => (left.toNat + right.toNat + carry.toNat) % modulus width
  | .sbb => (modulus width + left.toNat -
      (right.toNat + carry.toNat)) % modulus width

def carryResult (width : Width) (operation : CarryOperation)
    (left right : Value width) (carry : Bool) : Value width :=
  BitVec.ofNat width.bits (carryResultNat width operation left right carry)

/-- The signed mathematical total detects overflow without assuming that
adding the carry first leaves the right operand's sign unchanged. -/
def signedCarryTotal (width : Width) (operation : CarryOperation)
    (left right : Value width) (carry : Bool) : Int :=
  match operation with
  | .adc => signedValue width left + signedValue width right + (carry.toNat : Int)
  | .sbb => signedValue width left - signedValue width right - (carry.toNat : Int)

def lowByteParity (value : Nat) : Bool :=
  ((List.range 8).filter (fun bit => value / 2^bit % 2 == 1)).length % 2 == 0

/-- CF and AF are respectively carry/borrow out of the whole operand and
its low nibble. OF uses the signed range, PF only the low eight result bits,
SF the operand-width top bit, and ZF the modular result. DF, IF and TF retain
the actual input values. -/
def carryFlags (width : Width) (operation : CarryOperation)
    (left right : Value width) (old : Flags) : Flags :=
  let result := carryResult width operation left right old.carry
  let signed := signedCarryTotal width operation left right old.carry
  let half := (modulus width / 2 : Int)
  {old with
    carry := match operation with
      | .adc => decide (modulus width <= left.toNat + right.toNat + old.carry.toNat)
      | .sbb => decide (left.toNat < right.toNat + old.carry.toNat)
    auxiliary := match operation with
      | .adc => decide (16 <= left.toNat % 16 + right.toNat % 16 + old.carry.toNat)
      | .sbb => decide (left.toNat % 16 < right.toNat % 16 + old.carry.toNat)
    parity := lowByteParity result.toNat
    zero := result == 0
    sign := decide (modulus width / 2 <= result.toNat)
    overflow := decide (signed < -half ∨ half <= signed)}

/-- Register-only data adapters. General operand reads/writes belong to the
separate memory/operand action layer. These adapters never advance IP. -/
def carryWordData (st : ArchitecturalState) (operation : CarryOperation)
    (destination : Reg) (source : Word) : ArchitecturalState :=
  let left := st.regs destination
  let result := carryResult .word operation left source st.flags.carry
  let changed := SectorLisp.X86.setReg st destination result
  {changed with flags := carryFlags .word operation left source st.flags}

def carryByteData (st : ArchitecturalState) (operation : CarryOperation)
    (destination : ByteReg) (source : Byte) : ArchitecturalState :=
  let left := SectorLisp.X86.readByteReg st destination
  let result := carryResult .byte operation left source st.flags.carry
  let changed := SectorLisp.X86.writeByteReg st destination result
  {changed with flags := carryFlags .byte operation left source st.flags}

theorem carryFlags_control (width : Width) (operation : CarryOperation)
    (left right : Value width) (old : Flags) :
    (carryFlags width operation left right old).direction = old.direction ∧
    (carryFlags width operation left right old).interrupt = old.interrupt ∧
    (carryFlags width operation left right old).trap = old.trap :=
  ⟨rfl,rfl,rfl⟩

theorem carryWordData_frame (st : ArchitecturalState) (operation : CarryOperation)
    (destination : Reg) (source : Word) :
    (carryWordData st operation destination source).memory = st.memory ∧
    (carryWordData st operation destination source).segments = st.segments ∧
    (carryWordData st operation destination source).ip = st.ip :=
  ⟨rfl,rfl,rfl⟩

theorem carryByteData_frame (st : ArchitecturalState) (operation : CarryOperation)
    (destination : ByteReg) (source : Byte) :
    (carryByteData st operation destination source).memory = st.memory ∧
    (carryByteData st operation destination source).segments = st.segments ∧
    (carryByteData st operation destination source).ip = st.ip :=
  ⟨rfl,rfl,rfl⟩

/-- All eight binary ALU operations use the same width and operand values.
CMP returns a mathematical result here; the caller MUST suppress its write.
Undefined logical AF remains an explicit independent choice. -/
def aluResult (width : Width) (operation : AluOperation)
    (left right : Value width) (carry : Bool) : Value width :=
  match operation with
  | .add => carryResult width .adc left right false
  | .adc => carryResult width .adc left right carry
  | .sub | .cmp => carryResult width .sbb left right false
  | .sbb => carryResult width .sbb left right carry
  | .«and» => left &&& right
  | .«or» => left ||| right
  | .xor => left ^^^ right

def logicFlags (width : Width) (result : Value width) (old : Flags)
    (undefinedAuxiliary : Bool) : Flags :=
  {old with
    carry := false
    overflow := false
    parity := lowByteParity result.toNat
    zero := result == 0
    sign := decide (modulus width / 2 <= result.toNat)
    auxiliary := undefinedAuxiliary}

def aluFlags (width : Width) (operation : AluOperation)
    (left right : Value width) (old : Flags) (undefinedAuxiliary : Bool) : Flags :=
  match operation with
  | .add => carryFlags width .adc left right {old with carry := false}
  | .adc => carryFlags width .adc left right old
  | .sub | .cmp => carryFlags width .sbb left right {old with carry := false}
  | .sbb => carryFlags width .sbb left right old
  | .«and» | .«or» | .xor => logicFlags width
      (aluResult width operation left right old.carry) old undefinedAuxiliary

def aluWrites : AluOperation → Bool
  | .cmp => false
  | _ => true

/-- TEST has AND's flags and no write, independent of operand location. -/
def testFlags (width : Width) (left right : Value width) (old : Flags)
    (undefinedAuxiliary : Bool) : Flags :=
  logicFlags width (left &&& right) old undefinedAuxiliary

def unaryResult (width : Width) (operation : UnaryOperation)
    (value : Value width) : Value width :=
  match operation with
  | .inc => carryResult width .adc value 1 false
  | .dec => carryResult width .sbb value 1 false
  | .neg => carryResult width .sbb 0 value false
  | .«not» => value ^^^ BitVec.ofNat width.bits (modulus width - 1)

/-- INC/DEC preserve CF but define the other five arithmetic flags.
NEG is exactly zero minus the original value: CF iff value is nonzero,
including the most-negative signed operand overflow. NOT preserves all flags. -/
def unaryFlags (width : Width) (operation : UnaryOperation)
    (value : Value width) (old : Flags) : Flags :=
  match operation with
  | .inc => {carryFlags width .adc value 1 {old with carry := false}
      with carry := old.carry}
  | .dec => {carryFlags width .sbb value 1 {old with carry := false}
      with carry := old.carry}
  | .neg => carryFlags width .sbb 0 value {old with carry := false}
  | .«not» => old

theorem aluFlags_control (width : Width) (operation : AluOperation)
    (left right : Value width) (old : Flags) (undefinedAuxiliary : Bool) :
    (aluFlags width operation left right old undefinedAuxiliary).direction = old.direction ∧
    (aluFlags width operation left right old undefinedAuxiliary).interrupt = old.interrupt ∧
    (aluFlags width operation left right old undefinedAuxiliary).trap = old.trap := by
  cases operation <;> exact ⟨rfl,rfl,rfl⟩

theorem unaryFlags_control (width : Width) (operation : UnaryOperation)
    (value : Value width) (old : Flags) :
    (unaryFlags width operation value old).direction = old.direction ∧
    (unaryFlags width operation value old).interrupt = old.interrupt ∧
    (unaryFlags width operation value old).trap = old.trap := by
  cases operation <;> exact ⟨rfl,rfl,rfl⟩

end SectorLisp.Intel8086.Arithmetic

#print axioms SectorLisp.Intel8086.Arithmetic.carryFlags_control
#print axioms SectorLisp.Intel8086.Arithmetic.carryWordData_frame
#print axioms SectorLisp.Intel8086.Arithmetic.carryByteData_frame

#print axioms SectorLisp.Intel8086.Arithmetic.aluFlags_control
#print axioms SectorLisp.Intel8086.Arithmetic.unaryFlags_control
