import SlispCompiler.Correctness.FullImageNativeEventReady

/- Real AL/immediate CMP reads both operands, defines all six arithmetic flags
and suppresses destination writes. Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

def fullImageCmpAlDecoded (immediate : Byte) : Decoded := {
  rawPrefixes:=[],prefixAssessment:=assessPrefixes []
  instruction:=.alu .cmp .byte (.reg .al) (.immediate immediate)
  formValid:=by trivial,length:=2,remaining:=[] }
def fullImageCmpAlInstruction (immediate : Byte) : SectorLisp.X86.RuntimeCore.Instruction :=
  .base (.base (.core (.aluByte .cmp .al (.immediate immediate))))
def fullImageCmpAlArch (immediate : Byte) (before : ArchitecturalState) : ArchitecturalState :=
  ExecutionData.advance before (ArithmeticBus.flagged OperandBus.ramPlatform before before.memory
    (Arithmetic.aluFlags .byte .cmp (SectorLisp.X86.readByteReg before .al) immediate before.flags false)) 2

theorem fullImage_cmp_byte_result (left right : Byte) :
    Arithmetic.carryResult .byte .sbb left right false=left-right := by
  apply BitVec.eq_of_toNat_eq
  simp [Arithmetic.carryResult,Arithmetic.carryResultNat,
    Arithmetic.modulus,Width.bits,BitVec.toNat_sub,BitVec.toNat_ofNat]
  have bound := right.isLt
  congr 1
  omega

theorem fullImage_cmp_byte_flags (left right : Byte) (old : Flags) :
    Arithmetic.aluFlags .byte .cmp left right old false=
      SectorLisp.X86.byteAluFlags .cmp left right old := by
  have leftBound := left.isLt
  have rightBound := right.isLt
  unfold Arithmetic.aluFlags Arithmetic.carryFlags
  dsimp only
  rw [fullImage_cmp_byte_result]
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
    simp [leftLow,rightLow,leftHigh,rightHigh,resultHigh]
    refine ⟨rfl,?_⟩
    omega

theorem fullImage_cmp_al_arch (immediate : Byte) (before : ArchitecturalState) :
    fullImageCmpAlArch immediate before=SectorLisp.X86.RuntimeCore.execute false (fullImageCmpAlInstruction immediate) 2 before := by
  unfold fullImageCmpAlArch
  rw [fullImage_cmp_byte_flags]
  rfl

theorem fullImage_cmp_al_action (immediate : Byte) (profiles : ExecutionData.Profiles) (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 2 (fullImageCmpAlDecoded immediate).instruction
      before before.memory [] (fullImageCmpAlArch immediate before) before.memory := by
  exact ExecutionData.Action.arithmetic _ _ _ _ _ _
    (ArithmeticBus.Action.compare .byte (.reg .al) (.immediate immediate) before
      before.memory before.memory before.memory (SectorLisp.X86.readByteReg before .al) immediate [] []
      (OperandBus.Read.byteRegister .al before.memory)
      (ArithmeticBus.ReadSource.immediate (width:=.byte) immediate before.memory))
end SlispCompiler.Correctness
