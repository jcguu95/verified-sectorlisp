import SlispCompiler.Correctness.FullImageApplyDispatchAction

/- Actual TEST AL; retains the original independent logical auxiliary flag.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageTestAlDecoded : Decoded := {
  rawPrefixes:=[],prefixAssessment:=assessPrefixes []
  instruction:=.test .byte (.reg .al) (.operand (.reg .al))
  formValid:=by trivial,length:=2,remaining:=[] }

def fullImageTestAlInstruction : SectorLisp.X86.RuntimeCore.Instruction := .base (.testByte .al .al)

def fullImageTestAlArch (auxiliary : Bool) (before : ArchitecturalState) :=
  ExecutionData.advance before (ArithmeticBus.flagged OperandBus.ramPlatform before before.memory
    (Arithmetic.testFlags .byte (SectorLisp.X86.readByteReg before .al) (SectorLisp.X86.readByteReg before .al) before.flags auxiliary)) 2

theorem fullImage_test_al_flags (left right : Byte) (old : Flags) (auxiliary : Bool) :
    Arithmetic.testFlags .byte left right old auxiliary=SectorLisp.X86.byteLogicFlags (left &&& right) old auxiliary := by
  simp [Arithmetic.testFlags,Arithmetic.logicFlags,Arithmetic.modulus,Width.bits,
    Arithmetic.lowByteParity,SectorLisp.X86.byteLogicFlags,SectorLisp.X86.evenByteParity,BitVec.toNat_and]
  exact ⟨rfl,rfl,rfl⟩

theorem fullImage_test_al_arch (auxiliary : Bool) (before : ArchitecturalState) :
    fullImageTestAlArch auxiliary before=SectorLisp.X86.RuntimeCore.execute auxiliary fullImageTestAlInstruction 2 before := by
  unfold fullImageTestAlArch;rw [fullImage_test_al_flags];rfl

theorem fullImage_test_al_action (auxiliary : Bool) (profiles : ExecutionData.Profiles) (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 2 fullImageTestAlDecoded.instruction
      before before.memory [] (fullImageTestAlArch auxiliary before) before.memory := by
  apply ExecutionData.Action.arithmetic
  exact ArithmeticBus.Action.test .byte (.reg .al) (.operand (.reg .al)) before before.memory before.memory before.memory
    (SectorLisp.X86.readByteReg before .al) (SectorLisp.X86.readByteReg before .al) [] [] auxiliary (OperandBus.Read.byteRegister .al before.memory)
    (ArithmeticBus.ReadSource.operand _ _ _ _ _ (OperandBus.Read.byteRegister .al before.memory))

end SlispCompiler.Correctness
