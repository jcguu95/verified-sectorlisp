import SlispCompiler.Correctness.FullImageXorAxAction

/- Real word XOR reads AX and DI, writes the arithmetic result and retains
independent logical AF. Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

def fullImageEqXorDecoded : Decoded := {
  rawPrefixes:=[],prefixAssessment:=assessPrefixes []
  instruction:=.alu .xor .word (.reg .ax) (.operand (.reg .di))
  formValid:=by trivial,length:=2,remaining:=[] }
def fullImageEqXorInstruction : SectorLisp.X86.RuntimeCore.Instruction := .base (.xorWord .ax .di)

def fullImageEqXorDataArch (auxiliary : Bool) (before : ArchitecturalState) : ArchitecturalState :=
  ExecutionData.advance before (SectorLisp.X86.setReg
    (ArithmeticBus.flagged OperandBus.ramPlatform before before.memory
      (Arithmetic.aluFlags .word .xor (before.regs .ax) (before.regs .di) before.flags auxiliary))
    .ax (before.regs .ax ^^^ before.regs .di)) 2

theorem fullImage_eq_xor_data_arch (auxiliary : Bool) (before : ArchitecturalState) :
    fullImageEqXorDataArch auxiliary before=SectorLisp.X86.RuntimeCore.execute auxiliary fullImageEqXorInstruction 2 before := by
  unfold fullImageEqXorDataArch
  rw [fullImage_xor_word_flags]
  rfl

theorem fullImage_eq_xor_data_action (auxiliary : Bool) (profiles : ExecutionData.Profiles) (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 2 fullImageEqXorDecoded.instruction
      before before.memory [] (fullImageEqXorDataArch auxiliary before) before.memory := by
  apply ExecutionData.Action.arithmetic
  exact ArithmeticBus.Action.aluWrite .xor .word (.reg .ax) (.operand (.reg .di)) before _
    before.memory before.memory before.memory before.memory (before.regs .ax) (before.regs .di) [] [] [] auxiliary rfl
    (OperandBus.Read.wordRegister .ax before.memory)
    (ArithmeticBus.ReadSource.operand _ _ _ _ _ (OperandBus.Read.wordRegister .di before.memory))
    (OperandBus.Write.wordRegister .ax _ before.memory)

end SlispCompiler.Correctness
