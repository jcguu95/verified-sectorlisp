import SlispCompiler.Correctness.FullImageGcPrepArithmetic
import SectorLisp.X86.InternPreparationRep
set_option autoImplicit false

/- Actual word SUB BP,CX computes result and borrow/overflow flags.
The arithmetic action and runtime endpoint agree for every word. Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

def fullImageInternSubDecoded : Decoded := {
  rawPrefixes:=[],prefixAssessment:=assessPrefixes []
  instruction:=.alu .sub .word (.reg .bp) (.operand (.reg .cx))
  formValid:=by trivial,length:=2,remaining:=[] }
def fullImageInternSubInstruction : SectorLisp.X86.RuntimeCore.Instruction := SectorLisp.X86.internPreparationInstruction .subtractStart

def fullImageInternSubDataArch (before : ArchitecturalState) : ArchitecturalState :=
  ExecutionData.advance before (SectorLisp.X86.setReg
    (ArithmeticBus.flagged OperandBus.ramPlatform before before.memory
      (Arithmetic.aluFlags .word .sub (before.regs .bp) (before.regs .cx) before.flags false))
    .bp (before.regs .bp - before.regs .cx)) 2

theorem fullImage_intern_sub_data_arch (before : ArchitecturalState) :
    fullImageInternSubDataArch before=SectorLisp.X86.RuntimeCore.execute false fullImageInternSubInstruction 2 before := by
  unfold fullImageInternSubDataArch
  rw [fullImageGc_sub_word_flags]
  rfl

theorem fullImage_intern_sub_data_action (profiles : ExecutionData.Profiles) (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 2 fullImageInternSubDecoded.instruction
      before before.memory [] (fullImageInternSubDataArch before) before.memory := by
  unfold fullImageInternSubDataArch
  rw [←fullImageGc_sub_word_result (before.regs .bp) (before.regs .cx) before.flags.carry]
  apply ExecutionData.Action.arithmetic
  exact ArithmeticBus.Action.aluWrite .sub .word (.reg .bp) (.operand (.reg .cx)) before _
    before.memory before.memory before.memory before.memory (before.regs .bp) (before.regs .cx) [] [] [] false rfl
    (OperandBus.Read.wordRegister .bp before.memory)
    (ArithmeticBus.ReadSource.operand _ _ _ _ _ (OperandBus.Read.wordRegister .cx before.memory))
    (OperandBus.Write.wordRegister .bp _ before.memory)

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullImage_intern_sub_data_arch
#print axioms SlispCompiler.Correctness.fullImage_intern_sub_data_action
