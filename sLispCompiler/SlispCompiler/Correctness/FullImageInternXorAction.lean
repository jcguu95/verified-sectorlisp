/- Actual native XOR DI,DI; aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageXorAxAction

/- Real word XOR reads DI twice, writes the arithmetic result and retains
independent logical AF. Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

def fullImageInternXorDecoded : Decoded := {
  rawPrefixes:=[],prefixAssessment:=assessPrefixes []
  instruction:=.alu .xor .word (.reg .di) (.operand (.reg .di))
  formValid:=by trivial,length:=2,remaining:=[] }
def fullImageInternXorInstruction : SectorLisp.X86.RuntimeCore.Instruction := .base (.xorWord .di .di)

def fullImageInternXorDataArch (auxiliary : Bool) (before : ArchitecturalState) : ArchitecturalState :=
  ExecutionData.advance before (SectorLisp.X86.setReg
    (ArithmeticBus.flagged OperandBus.ramPlatform before before.memory
      (Arithmetic.aluFlags .word .xor (before.regs .di) (before.regs .di) before.flags auxiliary))
    .di (before.regs .di ^^^ before.regs .di)) 2

theorem fullImage_intern_xor_data_arch (auxiliary : Bool) (before : ArchitecturalState) :
    fullImageInternXorDataArch auxiliary before=SectorLisp.X86.RuntimeCore.execute auxiliary fullImageInternXorInstruction 2 before := by
  unfold fullImageInternXorDataArch
  rw [fullImage_xor_word_flags]
  rfl

theorem fullImage_intern_xor_data_action (auxiliary : Bool) (profiles : ExecutionData.Profiles) (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 2 fullImageInternXorDecoded.instruction
      before before.memory [] (fullImageInternXorDataArch auxiliary before) before.memory := by
  apply ExecutionData.Action.arithmetic
  exact ArithmeticBus.Action.aluWrite .xor .word (.reg .di) (.operand (.reg .di)) before _
    before.memory before.memory before.memory before.memory (before.regs .di) (before.regs .di) [] [] [] auxiliary rfl
    (OperandBus.Read.wordRegister .di before.memory)
    (ArithmeticBus.ReadSource.operand _ _ _ _ _ (OperandBus.Read.wordRegister .di before.memory))
    (OperandBus.Write.wordRegister .di _ before.memory)

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullImage_intern_xor_data_arch
#print axioms SlispCompiler.Correctness.fullImage_intern_xor_data_action
