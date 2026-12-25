import SlispCompiler.Correctness.FullImageGcCallerMovEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageXchgSiDecoded : Decoded := {
  rawPrefixes := []
  prefixAssessment := assessPrefixes []
  instruction := .xchg .word (.reg .ax) (.reg .si)
  formValid := by decide
  length := 1
  remaining := [] }

def fullImageXchgSiArch (before : ArchitecturalState) : ArchitecturalState :=
  SectorLisp.X86.execute (.xchgReg .ax .si) 1 before

/-- Register XCHG reads both original values before either write. -/
theorem fullImage_xchg_si_action (profiles : ExecutionData.Profiles)
    (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 1
      fullImageXchgSiDecoded.instruction before before.memory []
      (fullImageXchgSiArch before) before.memory := by
  exact ExecutionData.Action.transfer _ _ _ _ _ _
    (TransferBus.Action.xchg .word before (.reg .ax) (.reg .si)
      (before.regs .ax) (before.regs .si) before.memory before.memory before.memory
      before.memory before.memory [] [] [] []
      (SectorLisp.X86.setReg before .ax (before.regs .si))
      (SectorLisp.X86.setReg (SectorLisp.X86.setReg before .ax (before.regs .si)) .si (before.regs .ax))
      trivial (OperandBus.Read.wordRegister .ax before.memory)
      (OperandBus.Read.wordRegister .si before.memory)
      (OperandBus.Write.wordRegister .ax (before.regs .si) before.memory)
      (OperandBus.Write.wordRegister .si (before.regs .ax) before.memory))


end SlispCompiler.Correctness
