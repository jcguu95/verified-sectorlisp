import SlispCompiler.Correctness.FullImageGcPrepArithmetic

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

theorem fullImageGc_add_word_result (left right : Word) (carry : Bool) :
    Arithmetic.aluResult .word .add left right carry = left + right := by
  apply BitVec.eq_of_toNat_eq
  simp [Arithmetic.aluResult,Arithmetic.carryResult,Arithmetic.carryResultNat,
    Arithmetic.modulus,Width.bits,BitVec.toNat_add,BitVec.toNat_ofNat]

/-- The general word ADD flag bridge applies to the actual AX/DX operands,
including carry, nibble carry and signed overflow. -/
theorem fullImageGc_add_word_flags (left right : Word) (old : Flags) :
    Arithmetic.aluFlags .word .add left right old false =
      SectorLisp.X86.aluFlags .add left right old := by
  have leftBound := left.isLt
  have rightBound := right.isLt
  have result : Arithmetic.carryResult .word .adc left right false = left+right :=
    fullImageGc_add_word_result left right false
  unfold Arithmetic.aluFlags Arithmetic.carryFlags
  dsimp only
  rw [result]
  simp [Arithmetic.signedCarryTotal,Arithmetic.signedValue,Arithmetic.modulus,Width.bits,
    SectorLisp.X86.aluFlags,SectorLisp.X86.aluResult,
    Arithmetic.lowByteParity,SectorLisp.X86.evenParity]
  have resultNat : (left+right).toNat = if left.toNat+right.toNat < 65536 then left.toNat+right.toNat else left.toNat+right.toNat-65536 := by
    rw [BitVec.toNat_add]
    by_cases small : left.toNat+right.toNat < 65536
    · simp [small,Nat.mod_eq_of_lt small]
    · have lower : 65536 ≤ left.toNat+right.toNat := by omega
      rw [Nat.mod_eq_sub_mod lower,Nat.mod_eq_of_lt (by omega)]
      simp [small]
  have modNat : (left.toNat+right.toNat)%65536 = if left.toNat+right.toNat < 65536 then left.toNat+right.toNat else left.toNat+right.toNat-65536 := by
    simpa only [BitVec.toNat_add,show 2^16=65536 by rfl] using resultNat
  have sumEq : left.toNat+right.toNat = (left+right).toNat + (if left.toNat+right.toNat < 65536 then 0 else 65536) := by
    rw [resultNat]
    split <;> omega
  have leftLow : left.toNat < 32768 ↔ ¬ 32768 ≤ left.toNat := by omega
  have rightLow : right.toNat < 32768 ↔ ¬ 32768 ≤ right.toNat := by omega
  by_cases wrap : left.toNat+right.toNat < 65536 <;>
    by_cases leftHigh : 32768 ≤ left.toNat <;>
    by_cases rightHigh : 32768 ≤ right.toNat <;>
    by_cases resultHigh : 32768 ≤ (left+right).toNat
  all_goals
    simp only [resultNat,wrap,ite_true,ite_false] at resultHigh
    simp [leftLow,rightLow,leftHigh,rightHigh,resultNat,wrap,resultHigh]
    refine ⟨rfl,rfl,rfl,?_⟩
    simp only [modNat,wrap,ite_true,ite_false] at resultNat sumEq ⊢
    simp (failIfUnchanged := false) [resultHigh] <;> omega

end SlispCompiler.Correctness
