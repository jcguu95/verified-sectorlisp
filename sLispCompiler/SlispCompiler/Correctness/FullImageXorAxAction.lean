import SlispCompiler.Correctness.FullImageNativeEventReady

/- Real word XOR reads AX twice, writes the arithmetic result and retains
independent logical AF. Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

def fullImageXorAxDecoded : Decoded := {
  rawPrefixes:=[],prefixAssessment:=assessPrefixes []
  instruction:=.alu .xor .word (.reg .ax) (.operand (.reg .ax))
  formValid:=by trivial,length:=2,remaining:=[] }
def fullImageXorAxInstruction : SectorLisp.X86.RuntimeCore.Instruction := .base (.xorWord .ax .ax)

def fullImageXorAxDataArch (auxiliary : Bool) (before : ArchitecturalState) : ArchitecturalState :=
  ExecutionData.advance before (SectorLisp.X86.setReg
    (ArithmeticBus.flagged OperandBus.ramPlatform before before.memory
      (Arithmetic.aluFlags .word .xor (before.regs .ax) (before.regs .ax) before.flags auxiliary))
    .ax (before.regs .ax ^^^ before.regs .ax)) 2

theorem fullImage_xor_word_flags (left right : Word) (old : Flags) (auxiliary : Bool) :
    Arithmetic.aluFlags .word .xor left right old auxiliary=
      SectorLisp.X86.wordLogicFlags (left ^^^ right) old auxiliary := by
  simp [Arithmetic.aluFlags,Arithmetic.aluResult,Arithmetic.logicFlags,Arithmetic.modulus,Width.bits,
    Arithmetic.lowByteParity,SectorLisp.X86.wordLogicFlags,SectorLisp.X86.evenParity]
  exact ⟨rfl,rfl,rfl⟩

theorem fullImage_xor_ax_data_arch (auxiliary : Bool) (before : ArchitecturalState) :
    fullImageXorAxDataArch auxiliary before=SectorLisp.X86.RuntimeCore.execute auxiliary fullImageXorAxInstruction 2 before := by
  unfold fullImageXorAxDataArch
  rw [fullImage_xor_word_flags]
  rfl

theorem fullImage_xor_ax_data_action (auxiliary : Bool) (profiles : ExecutionData.Profiles) (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 2 fullImageXorAxDecoded.instruction
      before before.memory [] (fullImageXorAxDataArch auxiliary before) before.memory := by
  apply ExecutionData.Action.arithmetic
  exact ArithmeticBus.Action.aluWrite .xor .word (.reg .ax) (.operand (.reg .ax)) before _
    before.memory before.memory before.memory before.memory (before.regs .ax) (before.regs .ax) [] [] [] auxiliary rfl
    (OperandBus.Read.wordRegister .ax before.memory)
    (ArithmeticBus.ReadSource.operand _ _ _ _ _ (OperandBus.Read.wordRegister .ax before.memory))
    (OperandBus.Write.wordRegister .ax _ before.memory)

end SlispCompiler.Correctness
