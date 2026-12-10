import SectorLisp.Intel8086.DecimalAction

namespace SectorLisp.Intel8086.DecimalASCIIUniversal

open DecimalAction DecimalValues

/-- This API must be loaded against r2067's revised two unpacked histories.
These are bounded source input bytes, never a chosen after-state or oracle. -/
def unpackedByte (high : Fin 16) (digit : DecimalDigit) : Byte :=
  BitVec.ofNat 8 (16 * high.val + digit.val)

def actualBefore (st : ArchitecturalState) (high : Fin 16)
    (digit : DecimalDigit) (carry : Bool) : ArchitecturalState :=
  { SectorLisp.X86.writeByteReg st .al (unpackedByte high digit) with
    flags := {st.flags with carry := carry} }

def actualAdded (st : ArchitecturalState) (leftHigh rightHigh : Fin 16)
    (left right : DecimalDigit) (carry : Bool) : ArchitecturalState :=
  Arithmetic.carryByteData (actualBefore st leftHigh left carry)
    .adc .al (unpackedByte rightHigh right)

def actualSubtracted (st : ArchitecturalState) (leftHigh rightHigh : Fin 16)
    (left right : DecimalDigit) (borrow : Bool) : ArchitecturalState :=
  Arithmetic.carryByteData (actualBefore st leftHigh left borrow)
    .sbb .al (unpackedByte rightHigh right)

/-- Universal source arithmetic-to-history bridge still to prove on remote host.
The operands' high nibbles vary independently through all16 values. -/
def AdditionHistoryGoal : Prop :=
  ∀ (st : ArchitecturalState) (leftHigh rightHigh : Fin 16)
    (left right : DecimalDigit) (carry : Bool),
    unpackedAddHistory (actualAdded st leftHigh rightHigh left right carry)
      left right carry

def SubtractionHistoryGoal : Prop :=
  ∀ (st : ArchitecturalState) (leftHigh rightHigh : Fin 16)
    (left right : DecimalDigit) (borrow : Bool),
    unpackedSubtractHistory (actualSubtracted st leftHigh rightHigh left right borrow)
      left right borrow

def addChoice (st : ArchitecturalState) (left right : DecimalDigit)
    (carry : Bool) : Flags :=
  let result := aaaWithCarry left right carry (ah st)
  {st.flags with carry := result.carry, auxiliary := result.auxiliary}

def subChoice (st : ArchitecturalState) (left right : DecimalDigit)
    (borrow : Bool) : Flags :=
  let result := aasWithBorrow left right borrow (ah st)
  {st.flags with carry := result.carry, auxiliary := result.auxiliary}

/-- General bounded input-history witness forces the SOURCE-defined branch,
for any actual incoming state, not just the fixed ASCII30h example. -/
theorem valid_add_history_has_specified_output (st : ArchitecturalState)
    (left right : DecimalDigit) (carry : Bool)
    (history : unpackedAddHistory st left right carry) :
    specifiedOutput .aaa st (aaaWithCarry left right carry (ah st)).toDigits
      (addChoice st left right carry) :=
  ⟨left, right, carry, history, rfl, rfl, rfl⟩

theorem valid_sub_history_has_specified_output (st : ArchitecturalState)
    (left right : DecimalDigit) (borrow : Bool)
    (history : unpackedSubtractHistory st left right borrow) :
    specifiedOutput .aas st (aasWithBorrow left right borrow (ah st)).toDigits
      (subChoice st left right borrow) :=
  ⟨left, right, borrow, history, rfl, rfl, rfl⟩

theorem valid_add_history_is_valid (st : ArchitecturalState)
    (left right : DecimalDigit) (carry : Bool)
    (history : unpackedAddHistory st left right carry) : validInput .aaa st :=
  ⟨_, _, valid_add_history_has_specified_output st left right carry history⟩

theorem valid_sub_history_is_valid (st : ArchitecturalState)
    (left right : DecimalDigit) (borrow : Bool)
    (history : unpackedSubtractHistory st left right borrow) : validInput .aas st :=
  ⟨_, _, valid_sub_history_has_specified_output st left right borrow history⟩

/-- These goals require ALL permitted actual Action outputs, not an existence
witness. Independent undefined flags may vary; the four defined effects may not.
AH is taken from the actual incoming arithmetic state to avoid assuming its
unchanged value instead of proving byte-register overlap correctness. -/
def AdditionEffectsGoal : Prop :=
  ∀ (st : ArchitecturalState) (leftHigh rightHigh : Fin 16)
    (left right : DecimalDigit) (carry : Bool)
    (profile : AamResultWidth) (out : ArchitecturalState),
    let incoming := actualAdded st leftHigh rightHigh left right carry
    let expected := aaaWithCarry left right carry (ah incoming)
    Action .aaa profile incoming out →
      al out = expected.al ∧ ah out = expected.ah ∧
      out.flags.carry = expected.carry ∧ out.flags.auxiliary = expected.auxiliary

def SubtractionEffectsGoal : Prop :=
  ∀ (st : ArchitecturalState) (leftHigh rightHigh : Fin 16)
    (left right : DecimalDigit) (borrow : Bool)
    (profile : AamResultWidth) (out : ArchitecturalState),
    let incoming := actualSubtracted st leftHigh rightHigh left right borrow
    let expected := aasWithBorrow left right borrow (ah incoming)
    Action .aas profile incoming out →
      al out = expected.al ∧ ah out = expected.ah ∧
      out.flags.carry = expected.carry ∧ out.flags.auxiliary = expected.auxiliary

end SectorLisp.Intel8086.DecimalASCIIUniversal

#print axioms SectorLisp.Intel8086.DecimalASCIIUniversal.valid_add_history_has_specified_output
#print axioms SectorLisp.Intel8086.DecimalASCIIUniversal.valid_sub_history_has_specified_output
#print axioms SectorLisp.Intel8086.DecimalASCIIUniversal.valid_add_history_is_valid
#print axioms SectorLisp.Intel8086.DecimalASCIIUniversal.valid_sub_history_is_valid
