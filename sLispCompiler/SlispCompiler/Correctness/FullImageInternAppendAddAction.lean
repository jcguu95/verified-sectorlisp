import SlispCompiler.Correctness.FullImageNativeEventReady
import SlispCompiler.Correctness.FullImageGcAddWordArithmetic

/- Real word ADD reads AX and CX and writes its full arithmetic result/flags. Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

def fullImageInternAppendAddDecoded : Decoded := {
  rawPrefixes:=[],prefixAssessment:=assessPrefixes []
  instruction:=.alu .add .word (.reg .ax) (.operand (.reg .cx))
  formValid:=by trivial,length:=2,remaining:=[] }
def fullImageInternAppendAddInstruction : SectorLisp.X86.RuntimeCore.Instruction := .base (.base (.core (.alu .add (.reg .ax) (.reg .cx))))

def fullImageInternAppendAddDataArch (auxiliary : Bool) (before : ArchitecturalState) : ArchitecturalState :=
  ExecutionData.advance before (SectorLisp.X86.setReg
    (ArithmeticBus.flagged OperandBus.ramPlatform before before.memory
      (Arithmetic.aluFlags .word .add (before.regs .ax) (before.regs .cx) before.flags auxiliary))
    .ax (before.regs .ax + before.regs .cx)) 2

theorem fullImage_intern_append_add_word_flags (left right : Word) (old : Flags) (auxiliary : Bool) :
    Arithmetic.aluFlags .word .add left right old auxiliary=SectorLisp.X86.aluFlags .add left right old :=
  fullImageGc_add_word_flags left right old

theorem fullImage_intern_append_add_data_arch (auxiliary : Bool) (before : ArchitecturalState) :
    fullImageInternAppendAddDataArch auxiliary before=SectorLisp.X86.RuntimeCore.execute auxiliary fullImageInternAppendAddInstruction 2 before := by
  unfold fullImageInternAppendAddDataArch
  rw [fullImage_intern_append_add_word_flags]
  rfl

theorem fullImage_intern_append_add_data_action (auxiliary : Bool) (profiles : ExecutionData.Profiles) (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 2 fullImageInternAppendAddDecoded.instruction
      before before.memory [] (fullImageInternAppendAddDataArch auxiliary before) before.memory := by
  apply ExecutionData.Action.arithmetic
  have result := fullImageGc_add_word_result (before.regs .ax) (before.regs .cx) before.flags.carry
  rw [←result]
  exact ArithmeticBus.Action.aluWrite .add .word (.reg .ax) (.operand (.reg .cx)) before _
    before.memory before.memory before.memory before.memory (before.regs .ax) (before.regs .cx) [] [] [] auxiliary rfl
    (OperandBus.Read.wordRegister .ax before.memory)
    (ArithmeticBus.ReadSource.operand _ _ _ _ _ (OperandBus.Read.wordRegister .cx before.memory))
    (OperandBus.Write.wordRegister .ax _ before.memory)

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullImage_intern_append_add_data_action
#print axioms SlispCompiler.Correctness.fullImage_intern_append_add_data_arch
