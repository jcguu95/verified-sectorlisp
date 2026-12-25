import SlispCompiler.Correctness.FullImageApplyDispatchAction

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageTestDiDecoded : Decoded := {
  rawPrefixes:=[],prefixAssessment:=assessPrefixes []
  instruction:=.test .word (.reg .di) (.operand (.reg .di))
  formValid:=by trivial,length:=2,remaining:=[] }

def fullImageTestDiInstruction : SectorLisp.X86.RuntimeCore.Instruction := .base (.testWord .di .di)

def fullImageTestDiArch (auxiliary : Bool) (before : ArchitecturalState) :=
  ExecutionData.advance before (ArithmeticBus.flagged OperandBus.ramPlatform before before.memory
    (Arithmetic.testFlags .word (before.regs .di) (before.regs .di) before.flags auxiliary)) 2

theorem fullImage_test_di_arch (auxiliary : Bool) (before : ArchitecturalState) :
    fullImageTestDiArch auxiliary before=SectorLisp.X86.RuntimeCore.execute auxiliary fullImageTestDiInstruction 2 before := by
  unfold fullImageTestDiArch;rw [fullImage_apply_test_flags];rfl

theorem fullImage_test_di_action (auxiliary : Bool) (profiles : ExecutionData.Profiles) (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 2 fullImageTestDiDecoded.instruction
      before before.memory [] (fullImageTestDiArch auxiliary before) before.memory := by
  apply ExecutionData.Action.arithmetic
  exact ArithmeticBus.Action.test .word (.reg .di) (.operand (.reg .di)) before before.memory before.memory before.memory
    (before.regs .di) (before.regs .di) [] [] auxiliary (OperandBus.Read.wordRegister .di before.memory)
    (ArithmeticBus.ReadSource.operand _ _ _ _ _ (OperandBus.Read.wordRegister .di before.memory))

end SlispCompiler.Correctness
