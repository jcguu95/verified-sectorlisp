import SlispCompiler.Correctness.FullImageApplyDispatchAction

/- Actual TEST SI; retains the original independent logical auxiliary flag.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageTestSiDecoded : Decoded := {
  rawPrefixes:=[],prefixAssessment:=assessPrefixes []
  instruction:=.test .word (.reg .si) (.operand (.reg .si))
  formValid:=by trivial,length:=2,remaining:=[] }

def fullImageTestSiInstruction : SectorLisp.X86.RuntimeCore.Instruction := .base (.testWord .si .si)

def fullImageTestSiArch (auxiliary : Bool) (before : ArchitecturalState) :=
  ExecutionData.advance before (ArithmeticBus.flagged OperandBus.ramPlatform before before.memory
    (Arithmetic.testFlags .word (before.regs .si) (before.regs .si) before.flags auxiliary)) 2

theorem fullImage_test_si_arch (auxiliary : Bool) (before : ArchitecturalState) :
    fullImageTestSiArch auxiliary before=SectorLisp.X86.RuntimeCore.execute auxiliary fullImageTestSiInstruction 2 before := by
  unfold fullImageTestSiArch;rw [fullImage_apply_test_flags];rfl

theorem fullImage_test_si_action (auxiliary : Bool) (profiles : ExecutionData.Profiles) (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 2 fullImageTestSiDecoded.instruction
      before before.memory [] (fullImageTestSiArch auxiliary before) before.memory := by
  apply ExecutionData.Action.arithmetic
  exact ArithmeticBus.Action.test .word (.reg .si) (.operand (.reg .si)) before before.memory before.memory before.memory
    (before.regs .si) (before.regs .si) [] [] auxiliary (OperandBus.Read.wordRegister .si before.memory)
    (ArithmeticBus.ReadSource.operand _ _ _ _ _ (OperandBus.Read.wordRegister .si before.memory))

end SlispCompiler.Correctness
