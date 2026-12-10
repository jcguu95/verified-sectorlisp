import SectorLisp.Intel8086.DecimalASCIIArithmetic

namespace SectorLisp.Intel8086.DecimalASCIIUniqueness

open DecimalAction DecimalValues DecimalASCIIArithmetic

theorem inputBit_bound (input : Bool) : input.toNat <= 1 := by
  cases input <;> simp

/-- Two possible unpacked addition totals lie in 0..19. Low nibble and AF's
carry out of bit3 fix the actual total, even if many high-nibble histories fit. -/
theorem additionTotal_unique {first second : Nat}
    (firstBound : first < 20) (secondBound : second < 20)
    (sameLow : first % 16 = second % 16)
    (sameAuxiliary : decide (16 <= first) = decide (16 <= second)) :
    first = second := by
  by_cases firstCarry : 16 <= first
  · have secondCarry : 16 <= second := by
      simpa [firstCarry] using sameAuxiliary.symm
    omega
  · have secondCarry : ¬ 16 <= second := by
      simpa [firstCarry] using sameAuxiliary.symm
    omega

/-- Encode signed decimal difference -10..9 as amount=10+difference in0..19.
Its shifted low nibble and AF's borrow distinction fix the actual difference. -/
theorem subtractionAmount_unique {first second : Nat}
    (firstBound : first < 20) (secondBound : second < 20)
    (sameLow : (first + 6) % 16 = (second + 6) % 16)
    (sameAuxiliary : decide (first < 10) = decide (second < 10)) :
    first = second := by
  by_cases firstBorrow : first < 10
  · have secondBorrow : second < 10 := by
      simpa [firstBorrow] using sameAuxiliary.symm
    omega
  · have secondBorrow : ¬ second < 10 := by
      simpa [firstBorrow] using sameAuxiliary.symm
    omega

theorem add_history_low (st : ArchitecturalState)
    (left right : DecimalDigit) (input : Bool)
    (history : unpackedAddHistory st left right input) :
    (left.val + right.val + input.toNat) % 16 = (al st).toNat % 16 := by
  rcases history with ⟨leftHigh, rightHigh, actualAL, _, _⟩
  have actualNat := congrArg BitVec.toNat actualAL
  change (al st).toNat =
    (16 * leftHigh.val + left.val + (16 * rightHigh.val + right.val) + input.toNat) % 256
    at actualNat
  omega

theorem add_history_auxiliary (st : ArchitecturalState)
    (left right : DecimalDigit) (input : Bool)
    (history : unpackedAddHistory st left right input) :
    st.flags.auxiliary = decide (16 <= left.val + right.val + input.toNat) := by
  rcases history with ⟨_, _, _, _, auxiliary⟩
  exact auxiliary

theorem all_add_histories_same_total (st : ArchitecturalState)
    (left₁ right₁ left₂ right₂ : DecimalDigit) (input₁ input₂ : Bool)
    (first : unpackedAddHistory st left₁ right₁ input₁)
    (second : unpackedAddHistory st left₂ right₂ input₂) :
    left₁.val + right₁.val + input₁.toNat =
      left₂.val + right₂.val + input₂.toNat := by
  have left₁Bound := left₁.isLt
  have right₁Bound := right₁.isLt
  have left₂Bound := left₂.isLt
  have right₂Bound := right₂.isLt
  have input₁Bound := inputBit_bound input₁
  have input₂Bound := inputBit_bound input₂
  apply additionTotal_unique (by omega) (by omega)
  · exact (add_history_low st left₁ right₁ input₁ first).trans
      (add_history_low st left₂ right₂ input₂ second).symm
  · exact (add_history_auxiliary st left₁ right₁ input₁ first).symm.trans
      (add_history_auxiliary st left₂ right₂ input₂ second)

def subtractionAmount (left right : DecimalDigit) (input : Bool) : Nat :=
  10 + left.val - (right.val + input.toNat)

theorem sub_history_low (st : ArchitecturalState)
    (left right : DecimalDigit) (input : Bool)
    (history : unpackedSubtractHistory st left right input) :
    (subtractionAmount left right input + 6) % 16 = (al st).toNat % 16 := by
  rcases history with ⟨leftHigh, rightHigh, actualAL, _, _⟩
  have actualNat := congrArg BitVec.toNat actualAL
  change (al st).toNat =
    (256 + (16 * leftHigh.val + left.val) -
      ((16 * rightHigh.val + right.val) + input.toNat)) % 256 at actualNat
  have leftHighBound := leftHigh.isLt
  have rightHighBound := rightHigh.isLt
  have leftBound := left.isLt
  have rightBound := right.isLt
  have inputBound := inputBit_bound input
  unfold subtractionAmount
  omega

theorem sub_history_auxiliary (st : ArchitecturalState)
    (left right : DecimalDigit) (input : Bool)
    (history : unpackedSubtractHistory st left right input) :
    st.flags.auxiliary = decide (subtractionAmount left right input < 10) := by
  rcases history with ⟨_, _, _, _, auxiliary⟩
  have leftBound := left.isLt
  have rightBound := right.isLt
  have inputBound := inputBit_bound input
  have sameCut : (subtractionAmount left right input < 10) ↔
      left.val < right.val + input.toNat := by
    unfold subtractionAmount
    omega
  simpa only [sameCut] using auxiliary

theorem all_sub_histories_same_amount (st : ArchitecturalState)
    (left₁ right₁ left₂ right₂ : DecimalDigit) (input₁ input₂ : Bool)
    (first : unpackedSubtractHistory st left₁ right₁ input₁)
    (second : unpackedSubtractHistory st left₂ right₂ input₂) :
    subtractionAmount left₁ right₁ input₁ = subtractionAmount left₂ right₂ input₂ := by
  have left₁Bound := left₁.isLt
  have right₁Bound := right₁.isLt
  have left₂Bound := left₂.isLt
  have right₂Bound := right₂.isLt
  have input₁Bound := inputBit_bound input₁
  have input₂Bound := inputBit_bound input₂
  apply subtractionAmount_unique
  · unfold subtractionAmount
    omega
  · unfold subtractionAmount
    omega
  · exact (sub_history_low st left₁ right₁ input₁ first).trans
      (sub_history_low st left₂ right₂ input₂ second).symm
  · exact (sub_history_auxiliary st left₁ right₁ input₁ first).symm.trans
      (sub_history_auxiliary st left₂ right₂ input₂ second)

end SectorLisp.Intel8086.DecimalASCIIUniqueness

#print axioms SectorLisp.Intel8086.DecimalASCIIUniqueness.inputBit_bound
#print axioms SectorLisp.Intel8086.DecimalASCIIUniqueness.additionTotal_unique
#print axioms SectorLisp.Intel8086.DecimalASCIIUniqueness.subtractionAmount_unique
#print axioms SectorLisp.Intel8086.DecimalASCIIUniqueness.add_history_low
#print axioms SectorLisp.Intel8086.DecimalASCIIUniqueness.add_history_auxiliary
#print axioms SectorLisp.Intel8086.DecimalASCIIUniqueness.all_add_histories_same_total
#print axioms SectorLisp.Intel8086.DecimalASCIIUniqueness.sub_history_low
#print axioms SectorLisp.Intel8086.DecimalASCIIUniqueness.sub_history_auxiliary
#print axioms SectorLisp.Intel8086.DecimalASCIIUniqueness.all_sub_histories_same_amount
