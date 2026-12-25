import SectorLisp.Intel8086.DecimalValues
import SectorLisp.Intel8086.MultiplyDivide
import SectorLisp.Intel8086.SignExtension

namespace SectorLisp.Intel8086.DecimalAction

open DecimalValues MultiplyDivide SignExtension

/-- The manual defines AAM flags but does not explicitly identify whether
ZF refers to AL alone or the full AH:AL result. This is explicit source-profile
data, not an independently chosen undefined ZF and not a new success premise. -/
inductive AamResultWidth where
  | lowByte | wholeWord

def al (st : ArchitecturalState) : Byte := SectorLisp.X86.readByteReg st .al
def ah (st : ArchitecturalState) : Byte := SectorLisp.X86.readByteReg st .ah

/-- Printed2-34 permits arbitrary upper nibbles for unpacked addition.
The witnesses retain the actual BYTE binary operation, including CF/AF and
byte wrap, while the decimal result uses only the original decimal digits. -/
def unpackedAddHistory (st : ArchitecturalState) (a b : DecimalDigit) (input : Bool) : Prop :=
  ∃ leftHigh rightHigh : Fin 16,
    let left := 16 * leftHigh.val + a.val
    let right := 16 * rightHigh.val + b.val
    al st = BitVec.ofNat 8 (left + right + input.toNat) ∧
    st.flags.carry = decide (256 <= left + right + input.toNat) ∧
    st.flags.auxiliary = decide (16 <= a.val + b.val + input.toNat)

/-- Likewise subtraction permits arbitrary upper nibbles. The incoming CF
is the actual full-byte borrow, AF is the low-nibble borrow; neither is
silently identified with the previous operation's independent input borrow. -/
def unpackedSubtractHistory (st : ArchitecturalState) (a b : DecimalDigit) (input : Bool) : Prop :=
  ∃ leftHigh rightHigh : Fin 16,
    let left := 16 * leftHigh.val + a.val
    let right := 16 * rightHigh.val + b.val
    al st = BitVec.ofNat 8 (256 + left - (right + input.toNat)) ∧
    st.flags.carry = decide (left < right + input.toNat) ∧
    st.flags.auxiliary = decide (a.val < b.val + input.toNat)

def packedAddHistory (st : ArchitecturalState) (a b : PackedDecimal) (input : Bool) : Prop :=
  al st = BitVec.ofNat 8 ((packedByte a.val).toNat + (packedByte b.val).toNat + input.toNat) ∧
  st.flags.carry = decide (256 <= (packedByte a.val).toNat + (packedByte b.val).toNat + input.toNat) ∧
  st.flags.auxiliary = decide
    (16 <= (packedByte a.val).toNat % 16 + (packedByte b.val).toNat % 16 + input.toNat)

def packedSubtractHistory (st : ArchitecturalState) (a b : PackedDecimal) (input : Bool) : Prop :=
  al st = BitVec.ofNat 8 (256 + (packedByte a.val).toNat - ((packedByte b.val).toNat + input.toNat)) ∧
  st.flags.carry = decide ((packedByte a.val).toNat < (packedByte b.val).toNat + input.toNat) ∧
  st.flags.auxiliary = decide
    ((packedByte a.val).toNat % 16 < (packedByte b.val).toNat % 16 + input.toNat)

/-- Validity is stated on the actual incoming bytes and old carry/auxiliary
flags, using only bounded decimal witnesses. It is not a machine endpoint,
firmware availability or recursive-success assumption. -/
def specifiedOutput (operation : AdjustOperation) (st : ArchitecturalState)
    (digits : Digits) (choice : Flags) : Prop :=
  match operation with
  | .aaa => ∃ a b : DecimalDigit, ∃ input : Bool, unpackedAddHistory st a b input ∧
      digits = (aaaWithCarry a b input (ah st)).toDigits ∧
      choice.carry = (aaaWithCarry a b input (ah st)).carry ∧
      choice.auxiliary = (aaaWithCarry a b input (ah st)).auxiliary
  | .aas => ∃ a b : DecimalDigit, ∃ input : Bool, unpackedSubtractHistory st a b input ∧
      digits = (aasWithBorrow a b input (ah st)).toDigits ∧
      choice.carry = (aasWithBorrow a b input (ah st)).carry ∧
      choice.auxiliary = (aasWithBorrow a b input (ah st)).auxiliary
  | .daa => ∃ a b : PackedDecimal, ∃ input : Bool, packedAddHistory st a b input ∧
      digits = (daaWithCarry a b input (ah st)).toDigits ∧
      choice.carry = (daaWithCarry a b input (ah st)).carry ∧
      choice.auxiliary = (daaWithCarry a b input (ah st)).auxiliary
  | .das => ∃ a b : PackedDecimal, ∃ input : Bool, packedSubtractHistory st a b input ∧
      digits = (dasWithBorrow a b input (ah st)).toDigits ∧
      choice.carry = (dasWithBorrow a b input (ah st)).carry ∧
      choice.auxiliary = (dasWithBorrow a b input (ah st)).auxiliary
  | .aam => ∃ a b : DecimalDigit,
      al st = BitVec.ofNat 8 (a.val * b.val) ∧ ah st = 0 ∧ digits = aamValues a b
  | .aad => ∃ high low : DecimalDigit,
      ah st = BitVec.ofNat 8 high.val ∧ al st = BitVec.ofNat 8 low.val ∧
      digits = aadValues high low
  | .cbw | .cwd => False

def validInput (operation : AdjustOperation) (st : ArchitecturalState) : Prop :=
  ∃ digits choice, specifiedOutput operation st digits choice

/-- On unspecified invalid-decimal input, only affected bytes are allowed
to vary. AAA/AAS still clear AL's high nibble. DAA/DAS never alter AH. All
values are typed bytes, so this nondeterminism is finite and width bounded. -/
def unspecifiedByteBounds (operation : AdjustOperation) (st : ArchitecturalState)
    (digits : Digits) : Prop :=
  match operation with
  | .aaa | .aas => digits.al.toNat < 16
  | .daa | .das => digits.ah = ah st
  | .aam => True
  | .aad => digits.ah = 0
  | .cbw | .cwd => False

def allowedOutput (operation : AdjustOperation) (st : ArchitecturalState)
    (digits : Digits) (choice : Flags) : Prop :=
  specifiedOutput operation st digits choice ∨
    (¬ validInput operation st ∧ unspecifiedByteBounds operation st digits)

def writeDigits (st : ArchitecturalState) (digits : Digits) : ArchitecturalState :=
  SectorLisp.X86.setReg st .ax (BitVec.ofNat 16 (256*digits.ah.toNat + digits.al.toNat))

/-- DAA follows the explicit prose's undefined OF, retaining the table's X
as a documented conflict. AAA/AAS's PF/SF/ZF/OF, and AAM/AAD's CF/AF/OF,
are independent undefined choices. All control flags are always preserved. -/
def adjustedFlags (operation : AdjustOperation) (profile : AamResultWidth)
    (st : ArchitecturalState) (digits : Digits) (choice : Flags) : Flags :=
  let base := undefinedArithmeticFlags st.flags choice
  let value := match operation, profile with
    | .aam, .wholeWord => 256*digits.ah.toNat + digits.al.toNat
    | _, _ => digits.al.toNat
  let half := match operation, profile with
    | .aam, .wholeWord => 32768
    | _, _ => 128
  match operation with
  | .aaa | .aas => base
  | .daa | .das | .aam | .aad => {base with
      parity := Arithmetic.lowByteParity digits.al.toNat
      zero := value == 0
      sign := decide (half <= value)}
  | .cbw | .cwd => st.flags

/-- Full architectural data relation, not merely a Fin10/Fin100 endpoint.
No state outside AX and the documented affected status flags may change.
Instruction fetching/IP advancement and source-policy selection are external. -/
def Action (operation : AdjustOperation) (profile : AamResultWidth)
    (st out : ArchitecturalState) : Prop :=
  match operation with
  | .cbw => out = cbwData st
  | .cwd => out = cwdData st
  | _ => ∃ digits choice, allowedOutput operation st digits choice ∧
      out = {writeDigits st digits with flags := adjustedFlags operation profile st digits choice}

theorem writeDigits_frame (st : ArchitecturalState) (digits : Digits) :
    (writeDigits st digits).memory = st.memory ∧
    (writeDigits st digits).segments = st.segments ∧
    (writeDigits st digits).ip = st.ip := ⟨rfl,rfl,rfl⟩

theorem Action_preserves_unaffected (operation : AdjustOperation)
    (profile : AamResultWidth) (st out : ArchitecturalState)
    (step : Action operation profile st out) :
    out.memory = st.memory ∧ out.segments = st.segments ∧ out.ip = st.ip ∧
    out.flags.direction = st.flags.direction ∧
    out.flags.interrupt = st.flags.interrupt ∧ out.flags.trap = st.flags.trap := by
  cases operation with
  | aaa =>
    rcases step with ⟨digits, choice, _, rfl⟩
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  | daa =>
    rcases step with ⟨digits, choice, _, rfl⟩
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  | aas =>
    rcases step with ⟨digits, choice, _, rfl⟩
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  | das =>
    rcases step with ⟨digits, choice, _, rfl⟩
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  | aam =>
    rcases step with ⟨digits, choice, _, rfl⟩
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  | aad =>
    rcases step with ⟨digits, choice, _, rfl⟩
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  | cbw =>
    change out = cbwData st at step
    subst out
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  | cwd =>
    change out = cwdData st at step
    subst out
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end SectorLisp.Intel8086.DecimalAction

#print axioms SectorLisp.Intel8086.DecimalAction.writeDigits_frame

#print axioms SectorLisp.Intel8086.DecimalAction.Action_preserves_unaffected
