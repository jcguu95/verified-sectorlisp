import SlispCompiler.Correctness.FullImageXchgSiAction

/- Real two-byte PRINT register exchange, including decoder operand order.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

def fullImagePrintXchgDecoded : Decoded := {
  rawPrefixes:=[],prefixAssessment:=assessPrefixes []
  instruction:=.xchg .word (.reg .si) (.reg .di)
  formValid:=by decide,length:=2,remaining:=[] }
def fullImagePrintXchgInstruction : SectorLisp.X86.RuntimeCore.Instruction := .base (.base (.core (.xchgReg .di .si)))
def fullImagePrintXchgDataArch (_auxiliary : Bool) (before : ArchitecturalState) : ArchitecturalState :=
  SectorLisp.X86.execute (.xchgReg .si .di) 2 before

theorem fullImage_print_xchg_data_arch (auxiliary : Bool) (before : ArchitecturalState) :
    fullImagePrintXchgDataArch auxiliary before=SectorLisp.X86.RuntimeCore.execute auxiliary fullImagePrintXchgInstruction 2 before := by
  unfold fullImagePrintXchgDataArch fullImagePrintXchgInstruction
  simp only [SectorLisp.X86.RuntimeCore.execute,SectorLisp.X86.LogicCore.execute,SectorLisp.X86.FullCore.execute,
    SectorLisp.X86.execute,SectorLisp.X86.setIp,SectorLisp.X86.setReg]
  congr 1
  funext reg
  cases reg <;> rfl

theorem fullImage_print_xchg_data_action (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 2
      fullImagePrintXchgDecoded.instruction before before.memory []
      (fullImagePrintXchgDataArch auxiliary before) before.memory := by
  exact ExecutionData.Action.transfer _ _ _ _ _ _
    (TransferBus.Action.xchg .word before (.reg .si) (.reg .di)
      (before.regs .si) (before.regs .di) before.memory before.memory before.memory
      before.memory before.memory [] [] [] []
      (SectorLisp.X86.setReg before .si (before.regs .di))
      (SectorLisp.X86.setReg (SectorLisp.X86.setReg before .si (before.regs .di)) .di (before.regs .si))
      trivial (OperandBus.Read.wordRegister .si before.memory)
      (OperandBus.Read.wordRegister .di before.memory)
      (OperandBus.Write.wordRegister .si (before.regs .di) before.memory)
      (OperandBus.Write.wordRegister .di (before.regs .si) before.memory))
end SlispCompiler.Correctness
