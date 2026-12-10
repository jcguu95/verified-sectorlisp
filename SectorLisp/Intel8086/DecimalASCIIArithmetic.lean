import SectorLisp.Intel8086.DecimalASCIIUniversal

namespace SectorLisp.Intel8086.DecimalASCIIArithmetic

open DecimalAction DecimalValues DecimalASCIIUniversal Arithmetic

/-- Every legal upper nibble and decimal digit form an actual BYTE without
truncation: at most F9h. This is the precise missing original-byte binding. -/
theorem unpackedByte_nat (high : Fin 16) (digit : DecimalDigit) :
    (unpackedByte high digit).toNat = 16 * high.val + digit.val := by
  have highBound := high.isLt
  have digitBound := digit.isLt
  change (16 * high.val + digit.val) % 256 = 16 * high.val + digit.val
  apply Nat.mod_eq_of_lt
  omega

theorem unpackedByte_low (high : Fin 16) (digit : DecimalDigit) :
    (unpackedByte high digit).toNat % 16 = digit.val := by
  rw [unpackedByte_nat]
  have digitBound := digit.isLt
  omega

/-- Writing AL and changing flags cannot alter the AL readback. The actual
X86 byte-register theorem handles all overlapping AX/AH representation. -/
theorem actualBefore_al (st : ArchitecturalState) (high : Fin 16)
    (digit : DecimalDigit) (carry : Bool) :
    al (actualBefore st high digit carry) = unpackedByte high digit := by
  change SectorLisp.X86.readByteReg
    (SectorLisp.X86.writeByteReg st .al (unpackedByte high digit)) .al = _
  exact SectorLisp.X86.readByteReg_write_same st .al (unpackedByte high digit)

theorem actualBefore_carry (st : ArchitecturalState) (high : Fin 16)
    (digit : DecimalDigit) (carry : Bool) :
    (actualBefore st high digit carry).flags.carry = carry := rfl

theorem actualCarryByte_al (st : ArchitecturalState) (operation : CarryOperation)
    (source : Byte) :
    al (carryByteData st operation .al source) =
      carryResult .byte operation (al st) source st.flags.carry := by
  change SectorLisp.X86.readByteReg (SectorLisp.X86.writeByteReg st .al
    (carryResult .byte operation (al st) source st.flags.carry)) .al = _
  exact SectorLisp.X86.readByteReg_write_same st .al
    (carryResult .byte operation (al st) source st.flags.carry)

theorem actualAdded_al (st : ArchitecturalState) (leftHigh rightHigh : Fin 16)
    (left right : DecimalDigit) (carry : Bool) :
    al (actualAdded st leftHigh rightHigh left right carry) =
      BitVec.ofNat 8 (16 * leftHigh.val + left.val +
        (16 * rightHigh.val + right.val) + carry.toNat) := by
  rw [actualAdded, actualCarryByte_al, actualBefore_al, actualBefore_carry]
  apply BitVec.eq_of_toNat_eq
  simp [carryResult, carryResultNat, modulus, Width.bits,
    unpackedByte_nat, BitVec.toNat_ofNat, Nat.mod_mod]

theorem actualSubtracted_al (st : ArchitecturalState) (leftHigh rightHigh : Fin 16)
    (left right : DecimalDigit) (borrow : Bool) :
    al (actualSubtracted st leftHigh rightHigh left right borrow) =
      BitVec.ofNat 8 (256 + (16 * leftHigh.val + left.val) -
        ((16 * rightHigh.val + right.val) + borrow.toNat)) := by
  rw [actualSubtracted, actualCarryByte_al, actualBefore_al, actualBefore_carry]
  apply BitVec.eq_of_toNat_eq
  simp [carryResult, carryResultNat, modulus, Width.bits,
    unpackedByte_nat, BitVec.toNat_ofNat, Nat.mod_mod]

theorem actualAdded_carry (st : ArchitecturalState) (leftHigh rightHigh : Fin 16)
    (left right : DecimalDigit) (carry : Bool) :
    (actualAdded st leftHigh rightHigh left right carry).flags.carry =
      decide (256 <= 16 * leftHigh.val + left.val +
        (16 * rightHigh.val + right.val) + carry.toNat) := by
  change decide (modulus .byte <=
    (al (actualBefore st leftHigh left carry)).toNat +
      (unpackedByte rightHigh right).toNat +
      (actualBefore st leftHigh left carry).flags.carry.toNat) = _
  rw [actualBefore_al, unpackedByte_nat, unpackedByte_nat, actualBefore_carry]
  rfl

theorem actualSubtracted_carry (st : ArchitecturalState) (leftHigh rightHigh : Fin 16)
    (left right : DecimalDigit) (borrow : Bool) :
    (actualSubtracted st leftHigh rightHigh left right borrow).flags.carry =
      decide (16 * leftHigh.val + left.val <
        (16 * rightHigh.val + right.val) + borrow.toNat) := by
  change decide ((al (actualBefore st leftHigh left borrow)).toNat <
    (unpackedByte rightHigh right).toNat +
      (actualBefore st leftHigh left borrow).flags.carry.toNat) = _
  rw [actualBefore_al, unpackedByte_nat, unpackedByte_nat, actualBefore_carry]

theorem actualAdded_auxiliary (st : ArchitecturalState) (leftHigh rightHigh : Fin 16)
    (left right : DecimalDigit) (carry : Bool) :
    (actualAdded st leftHigh rightHigh left right carry).flags.auxiliary =
      decide (16 <= left.val + right.val + carry.toNat) := by
  change decide (16 <= (al (actualBefore st leftHigh left carry)).toNat % 16 +
    (unpackedByte rightHigh right).toNat % 16 +
      (actualBefore st leftHigh left carry).flags.carry.toNat) = _
  rw [actualBefore_al, unpackedByte_low, unpackedByte_low, actualBefore_carry]

theorem actualSubtracted_auxiliary (st : ArchitecturalState) (leftHigh rightHigh : Fin 16)
    (left right : DecimalDigit) (borrow : Bool) :
    (actualSubtracted st leftHigh rightHigh left right borrow).flags.auxiliary =
      decide (left.val < right.val + borrow.toNat) := by
  change decide ((al (actualBefore st leftHigh left borrow)).toNat % 16 <
    (unpackedByte rightHigh right).toNat % 16 +
      (actualBefore st leftHigh left borrow).flags.carry.toNat) = _
  rw [actualBefore_al, unpackedByte_low, unpackedByte_low, actualBefore_carry]

/-- No endpoint/history assumption: the actual byte arithmetic produces all
three required history facts for arbitrary legal original upper nibbles. -/
theorem all_actual_additions_have_history : AdditionHistoryGoal := by
  intro st leftHigh rightHigh left right carry
  exact ⟨leftHigh, rightHigh, actualAdded_al st leftHigh rightHigh left right carry,
    actualAdded_carry st leftHigh rightHigh left right carry,
    actualAdded_auxiliary st leftHigh rightHigh left right carry⟩

theorem all_actual_subtractions_have_history : SubtractionHistoryGoal := by
  intro st leftHigh rightHigh left right borrow
  exact ⟨leftHigh, rightHigh, actualSubtracted_al st leftHigh rightHigh left right borrow,
    actualSubtracted_carry st leftHigh rightHigh left right borrow,
    actualSubtracted_auxiliary st leftHigh rightHigh left right borrow⟩

theorem all_actual_additions_are_valid (st : ArchitecturalState)
    (leftHigh rightHigh : Fin 16) (left right : DecimalDigit) (carry : Bool) :
    validInput .aaa (actualAdded st leftHigh rightHigh left right carry) :=
  valid_add_history_is_valid _ left right carry
    (all_actual_additions_have_history st leftHigh rightHigh left right carry)

theorem all_actual_subtractions_are_valid (st : ArchitecturalState)
    (leftHigh rightHigh : Fin 16) (left right : DecimalDigit) (borrow : Bool) :
    validInput .aas (actualSubtracted st leftHigh rightHigh left right borrow) :=
  valid_sub_history_is_valid _ left right borrow
    (all_actual_subtractions_have_history st leftHigh rightHigh left right borrow)

end SectorLisp.Intel8086.DecimalASCIIArithmetic

#print axioms SectorLisp.Intel8086.DecimalASCIIArithmetic.unpackedByte_nat
#print axioms SectorLisp.Intel8086.DecimalASCIIArithmetic.unpackedByte_low
#print axioms SectorLisp.Intel8086.DecimalASCIIArithmetic.actualBefore_al
#print axioms SectorLisp.Intel8086.DecimalASCIIArithmetic.actualBefore_carry
#print axioms SectorLisp.Intel8086.DecimalASCIIArithmetic.actualCarryByte_al
#print axioms SectorLisp.Intel8086.DecimalASCIIArithmetic.actualAdded_al
#print axioms SectorLisp.Intel8086.DecimalASCIIArithmetic.actualSubtracted_al
#print axioms SectorLisp.Intel8086.DecimalASCIIArithmetic.actualAdded_carry
#print axioms SectorLisp.Intel8086.DecimalASCIIArithmetic.actualSubtracted_carry
#print axioms SectorLisp.Intel8086.DecimalASCIIArithmetic.actualAdded_auxiliary
#print axioms SectorLisp.Intel8086.DecimalASCIIArithmetic.actualSubtracted_auxiliary
#print axioms SectorLisp.Intel8086.DecimalASCIIArithmetic.all_actual_additions_have_history
#print axioms SectorLisp.Intel8086.DecimalASCIIArithmetic.all_actual_subtractions_have_history
#print axioms SectorLisp.Intel8086.DecimalASCIIArithmetic.all_actual_additions_are_valid
#print axioms SectorLisp.Intel8086.DecimalASCIIArithmetic.all_actual_subtractions_are_valid
