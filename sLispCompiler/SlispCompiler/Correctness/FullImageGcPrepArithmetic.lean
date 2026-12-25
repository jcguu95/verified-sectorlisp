import SlispCompiler.Correctness.FullImageGcFiveEventExecution

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

theorem fullImageGc_add_dl_result (value : Byte) (carry : Bool) :
    Arithmetic.aluResult .byte .add value value carry = value + value := by
  apply BitVec.eq_of_toNat_eq
  simp [Arithmetic.aluResult,Arithmetic.carryResult,Arithmetic.carryResultNat,
    Arithmetic.modulus,Width.bits,BitVec.toNat_add,BitVec.toNat_ofNat]

/-- Uniform correspondence for actual ADD DL,DL, including signed overflow.
The proof uses modular arithmetic over every byte, not finite execution tests. -/
theorem fullImageGc_add_dl_flags (value : Byte) (old : Flags) :
    Arithmetic.aluFlags .byte .add value value old false =
      SectorLisp.X86.byteAluFlags .add value value old := by
  have bound := value.isLt
  have result : Arithmetic.carryResult .byte .adc value value false = value + value :=
    fullImageGc_add_dl_result value false
  unfold Arithmetic.aluFlags Arithmetic.carryFlags
  dsimp only
  rw [result]
  simp [Arithmetic.signedCarryTotal,Arithmetic.signedValue,Arithmetic.modulus,Width.bits,
    SectorLisp.X86.byteAluFlags,SectorLisp.X86.byteAluResult,
    Arithmetic.lowByteParity,SectorLisp.X86.evenByteParity]
  have low : value.toNat < 128 ↔ ¬ 128 ≤ value.toNat := by omega
  by_cases high : 128 ≤ value.toNat <;>
    by_cases resultHigh : 128 ≤ (value+value).toNat
  all_goals
    simp only [BitVec.toNat_add,show 2^8=256 by rfl] at resultHigh
    simp [low,high,BitVec.toNat_add,resultHigh]
    refine ⟨rfl,rfl,?_⟩
    omega

theorem fullImageGc_sub_word_result (left right : Word) (carry : Bool) :
    Arithmetic.aluResult .word .sub left right carry = left - right := by
  apply BitVec.eq_of_toNat_eq
  simp [Arithmetic.aluResult,Arithmetic.carryResult,Arithmetic.carryResultNat,
    Arithmetic.modulus,Width.bits,BitVec.toNat_sub,BitVec.toNat_ofNat]
  have bound := right.isLt
  congr 1
  omega

/-- The general word SUB flag bridge applies to the actual CX/SI operands,
including borrow, nibble borrow and signed overflow. -/
theorem fullImageGc_sub_word_flags (left right : Word) (old : Flags) :
    Arithmetic.aluFlags .word .sub left right old false =
      SectorLisp.X86.aluFlags .sub left right old := by
  have leftBound := left.isLt
  have rightBound := right.isLt
  have result : Arithmetic.carryResult .word .sbb left right false = left-right :=
    fullImageGc_sub_word_result left right false
  unfold Arithmetic.aluFlags Arithmetic.carryFlags
  dsimp only
  rw [result]
  simp [Arithmetic.signedCarryTotal,Arithmetic.signedValue,Arithmetic.modulus,Width.bits,
    SectorLisp.X86.aluFlags,SectorLisp.X86.aluResult,
    Arithmetic.lowByteParity,SectorLisp.X86.evenParity]
  have leftLow : left.toNat < 32768 ↔ ¬ 32768 ≤ left.toNat := by omega
  have rightLow : right.toNat < 32768 ↔ ¬ 32768 ≤ right.toNat := by omega
  by_cases leftHigh : 32768 ≤ left.toNat <;>
    by_cases rightHigh : 32768 ≤ right.toNat <;>
    by_cases resultHigh : 32768 ≤ (left-right).toNat
  all_goals
    simp only [BitVec.toNat_sub,show 2^16=65536 by rfl] at resultHigh
    simp [leftLow,rightLow,leftHigh,rightHigh,BitVec.toNat_sub,resultHigh]
    refine ⟨rfl,?_⟩
    omega

end SlispCompiler.Correctness
