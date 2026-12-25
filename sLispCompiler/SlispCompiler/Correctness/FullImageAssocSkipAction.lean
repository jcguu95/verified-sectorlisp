import SlispCompiler.Correctness.FullImageGcPrepArithmetic
import SlispCompiler.Correctness.FullImageAssocCode

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_assoc_sub_byte_result (left right : Byte) (carry : Bool) :
    Arithmetic.aluResult .byte .sub left right carry = left - right := by
  apply BitVec.eq_of_toNat_eq
  simp [Arithmetic.aluResult,Arithmetic.carryResult,Arithmetic.carryResultNat,
    Arithmetic.modulus,Width.bits,BitVec.toNat_sub,BitVec.toNat_ofNat]
  have bound := right.isLt
  congr 1
  omega

/-- The general byte SUB flag bridge applies to the actual byte operands,
including borrow, nibble borrow and signed overflow. -/
theorem fullImage_assoc_sub_byte_flags (left right : Byte) (old : Flags) :
    Arithmetic.aluFlags .byte .sub left right old false =
      SectorLisp.X86.byteAluFlags .sub left right old := by
  have leftBound := left.isLt
  have rightBound := right.isLt
  have result : Arithmetic.carryResult .byte .sbb left right false = left-right :=
    fullImage_assoc_sub_byte_result left right false
  unfold Arithmetic.aluFlags Arithmetic.carryFlags
  dsimp only
  rw [result]
  simp [Arithmetic.signedCarryTotal,Arithmetic.signedValue,Arithmetic.modulus,Width.bits,
    SectorLisp.X86.byteAluFlags,SectorLisp.X86.byteAluResult,
    Arithmetic.lowByteParity,SectorLisp.X86.evenByteParity]
  have leftLow : left.toNat < 128 ↔ ¬ 128 ≤ left.toNat := by omega
  have rightLow : right.toNat < 128 ↔ ¬ 128 ≤ right.toNat := by omega
  by_cases leftHigh : 128 ≤ left.toNat <;>
    by_cases rightHigh : 128 ≤ right.toNat <;>
    by_cases resultHigh : 128 ≤ (left-right).toNat
  all_goals
    simp only [BitVec.toNat_sub,show 2^8=256 by rfl] at resultHigh
    simp [leftLow,rightLow,leftHigh,rightHigh,BitVec.toNat_sub,resultHigh]
    refine ⟨rfl,?_⟩
    omega

theorem fullImage_assoc_cmp_byte_flags (left right : Byte) (old : Flags) :
    Arithmetic.aluFlags .byte .cmp left right old false=SectorLisp.X86.byteAluFlags .cmp left right old :=
  fullImage_assoc_sub_byte_flags left right old

def fullImageAssocSkipDecoded : Decoded := {
  rawPrefixes:=[],prefixAssessment:=assessPrefixes []
  instruction:=.alu .cmp .byte (.reg .al) (.immediate 0xaf)
  formValid:=by decide,length:=2,remaining:=[] }
def fullImageAssocSkipArch (before : ArchitecturalState) : ArchitecturalState :=
  ExecutionData.advance before (ArithmeticBus.flagged OperandBus.ramPlatform before before.memory
    (Arithmetic.aluFlags .byte .cmp (SectorLisp.X86.readByteReg before .al) 0xaf before.flags false)) 2

theorem fullImage_assoc_skip_arch (before : ArchitecturalState) :
    fullImageAssocSkipArch before=SectorLisp.X86.FullCore.execute (SectorLisp.X86.assocSiteInstruction .skip) 2 before := by
  exact congrArg (fun flags : Flags => ExecutionData.advance before
    (ArithmeticBus.flagged OperandBus.ramPlatform before before.memory flags) 2)
    (fullImage_assoc_cmp_byte_flags (SectorLisp.X86.readByteReg before .al) (BitVec.ofNat 8 175) before.flags)

theorem fullImage_assoc_skip_action (profiles : ExecutionData.Profiles) (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 2 fullImageAssocSkipDecoded.instruction
      before before.memory [] (fullImageAssocSkipArch before) before.memory :=
  ExecutionData.Action.arithmetic _ _ _ _ _ _ (ArithmeticBus.Action.compare .byte (.reg .al) (.immediate 0xaf) before
    before.memory before.memory before.memory (SectorLisp.X86.readByteReg before .al) 0xaf [] []
    (OperandBus.Read.byteRegister .al before.memory) (ArithmeticBus.ReadSource.immediate 0xaf before.memory))

end SlispCompiler.Correctness
