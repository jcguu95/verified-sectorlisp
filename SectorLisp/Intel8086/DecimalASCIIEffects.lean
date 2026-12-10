import SectorLisp.Intel8086.DecimalASCIIUniqueness

namespace SectorLisp.Intel8086.DecimalASCIIEffects

open DecimalAction DecimalValues DecimalASCIIUniversal DecimalASCIIArithmetic
  DecimalASCIIUniqueness

/-- Histories may differ in their source bytes, but the actual incoming AL/AF
fix the decimal total and therefore the complete defined AAA kernel. -/
theorem aaa_history_kernel_same (st : ArchitecturalState)
    (left₁ right₁ left₂ right₂ : DecimalDigit) (input₁ input₂ : Bool)
    (first : unpackedAddHistory st left₁ right₁ input₁)
    (second : unpackedAddHistory st left₂ right₂ input₂) :
    aaaWithCarry left₁ right₁ input₁ (ah st) =
      aaaWithCarry left₂ right₂ input₂ (ah st) := by
  have total := all_add_histories_same_total st left₁ right₁ left₂ right₂
    input₁ input₂ first second
  unfold aaaWithCarry
  rw [total]

/-- The actual low-nibble borrow remains part of every valid SBB history. -/
theorem sub_history_borrow (st : ArchitecturalState)
    (left right : DecimalDigit) (input : Bool)
    (history : unpackedSubtractHistory st left right input) :
    st.flags.auxiliary = decide (left.val < right.val + input.toNat) := by
  rcases history with ⟨_, _, _, _, auxiliary⟩
  exact auxiliary

theorem aas_history_kernel_same (st : ArchitecturalState)
    (left₁ right₁ left₂ right₂ : DecimalDigit) (input₁ input₂ : Bool)
    (first : unpackedSubtractHistory st left₁ right₁ input₁)
    (second : unpackedSubtractHistory st left₂ right₂ input₂) :
    aasWithBorrow left₁ right₁ input₁ (ah st) =
      aasWithBorrow left₂ right₂ input₂ (ah st) := by
  have amount := all_sub_histories_same_amount st left₁ right₁ left₂ right₂
    input₁ input₂ first second
  have borrow : decide (left₁.val < right₁.val + input₁.toNat) =
      decide (left₂.val < right₂.val + input₂.toNat) :=
    (sub_history_borrow st left₁ right₁ input₁ first).symm.trans
      (sub_history_borrow st left₂ right₂ input₂ second)
  change 10 + left₁.val - (right₁.val + input₁.toNat) =
    10 + left₂.val - (right₂.val + input₂.toNat) at amount
  unfold aasWithBorrow
  rw [amount, borrow]

/-- AX packing is transparent for both actual byte-register reads. These
facts apply to arbitrary typed bytes, without assuming an expected endpoint. -/
theorem writeDigits_al (st : ArchitecturalState) (digits : Digits) :
    al (writeDigits st digits) = digits.al := by
  have lowBound := digits.al.isLt
  have highBound := digits.ah.isLt
  apply BitVec.eq_of_toNat_eq
  simp [al, writeDigits, SectorLisp.X86.readByteReg,
    SectorLisp.X86.byteRegWord, SectorLisp.X86.byteRegHigh,
    SectorLisp.X86.setReg, BitVec.toNat_ofNat]
  omega

theorem writeDigits_ah (st : ArchitecturalState) (digits : Digits) :
    ah (writeDigits st digits) = digits.ah := by
  have lowBound := digits.al.isLt
  have highBound := digits.ah.isLt
  apply BitVec.eq_of_toNat_eq
  simp [ah, writeDigits, SectorLisp.X86.readByteReg,
    SectorLisp.X86.byteRegWord, SectorLisp.X86.byteRegHigh,
    SectorLisp.X86.setReg, BitVec.toNat_ofNat]
  omega

/-- For every Action output, valid input excludes the unspecified branch.
The specified witness can be any valid history; kernel uniqueness connects
it to the actual ADC history. PF/SF/ZF/OF remain completely unconstrained. -/
theorem all_actual_addition_effects : AdditionEffectsGoal := by
  intro st leftHigh rightHigh left right input profile out
  dsimp only
  intro step
  let incoming := actualAdded st leftHigh rightHigh left right input
  have actualHistory : unpackedAddHistory incoming left right input :=
    all_actual_additions_have_history st leftHigh rightHigh left right input
  have valid : validInput .aaa incoming :=
    valid_add_history_is_valid incoming left right input actualHistory
  change Action .aaa profile incoming out at step
  rcases step with ⟨digits, choice, allowed, output⟩
  have specified : specifiedOutput .aaa incoming digits choice := by
    rcases allowed with specified | ⟨invalid, _⟩
    · exact specified
    · exact False.elim (invalid valid)
  rcases specified with ⟨a, b, carry, history, digitEq, carryEq, auxiliaryEq⟩
  have kernel := aaa_history_kernel_same incoming a b left right carry input
    history actualHistory
  have digitResult : digits = (aaaWithCarry left right input (ah incoming)).toDigits :=
    digitEq.trans (congrArg Adjusted.toDigits kernel)
  have carryResult : choice.carry = (aaaWithCarry left right input (ah incoming)).carry :=
    carryEq.trans (congrArg Adjusted.carry kernel)
  have auxiliaryResult : choice.auxiliary =
      (aaaWithCarry left right input (ah incoming)).auxiliary :=
    auxiliaryEq.trans (congrArg Adjusted.auxiliary kernel)
  subst out
  change al (writeDigits incoming digits) = _ ∧
    ah (writeDigits incoming digits) = _ ∧ choice.carry = _ ∧ choice.auxiliary = _
  refine ⟨?_, ?_, carryResult, auxiliaryResult⟩
  · rw [writeDigits_al, digitResult]
  · rw [writeDigits_ah, digitResult]

/-- This quantifies over all actual SBB inputs and all permitted AAS outputs,
including every source profile and every independent undefined-flag choice. -/
theorem all_actual_subtraction_effects : SubtractionEffectsGoal := by
  intro st leftHigh rightHigh left right input profile out
  dsimp only
  intro step
  let incoming := actualSubtracted st leftHigh rightHigh left right input
  have actualHistory : unpackedSubtractHistory incoming left right input :=
    all_actual_subtractions_have_history st leftHigh rightHigh left right input
  have valid : validInput .aas incoming :=
    valid_sub_history_is_valid incoming left right input actualHistory
  change Action .aas profile incoming out at step
  rcases step with ⟨digits, choice, allowed, output⟩
  have specified : specifiedOutput .aas incoming digits choice := by
    rcases allowed with specified | ⟨invalid, _⟩
    · exact specified
    · exact False.elim (invalid valid)
  rcases specified with ⟨a, b, borrow, history, digitEq, carryEq, auxiliaryEq⟩
  have kernel := aas_history_kernel_same incoming a b left right borrow input
    history actualHistory
  have digitResult : digits = (aasWithBorrow left right input (ah incoming)).toDigits :=
    digitEq.trans (congrArg Adjusted.toDigits kernel)
  have carryResult : choice.carry = (aasWithBorrow left right input (ah incoming)).carry :=
    carryEq.trans (congrArg Adjusted.carry kernel)
  have auxiliaryResult : choice.auxiliary =
      (aasWithBorrow left right input (ah incoming)).auxiliary :=
    auxiliaryEq.trans (congrArg Adjusted.auxiliary kernel)
  subst out
  change al (writeDigits incoming digits) = _ ∧
    ah (writeDigits incoming digits) = _ ∧ choice.carry = _ ∧ choice.auxiliary = _
  refine ⟨?_, ?_, carryResult, auxiliaryResult⟩
  · rw [writeDigits_al, digitResult]
  · rw [writeDigits_ah, digitResult]

end SectorLisp.Intel8086.DecimalASCIIEffects

#print axioms SectorLisp.Intel8086.DecimalASCIIEffects.aaa_history_kernel_same
#print axioms SectorLisp.Intel8086.DecimalASCIIEffects.sub_history_borrow
#print axioms SectorLisp.Intel8086.DecimalASCIIEffects.aas_history_kernel_same
#print axioms SectorLisp.Intel8086.DecimalASCIIEffects.writeDigits_al
#print axioms SectorLisp.Intel8086.DecimalASCIIEffects.writeDigits_ah
#print axioms SectorLisp.Intel8086.DecimalASCIIEffects.all_actual_addition_effects
#print axioms SectorLisp.Intel8086.DecimalASCIIEffects.all_actual_subtraction_effects
