import SlispCompiler.Correctness.FullImageGcCallerMovEvents

/- Actual accumulator exchange opcode92. Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageXchgDxDecoded : Decoded := {
  rawPrefixes := []
  prefixAssessment := assessPrefixes []
  instruction := .xchg .word (.reg .ax) (.reg .dx)
  formValid := by decide
  length := 1
  remaining := [] }

def fullImageXchgDxArch (before : ArchitecturalState) : ArchitecturalState :=
  SectorLisp.X86.execute (.xchgReg .ax .dx) 1 before

/-- Register XCHG reads both original values before either write. -/
theorem fullImage_xchg_dx_action (profiles : ExecutionData.Profiles)
    (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 1
      fullImageXchgDxDecoded.instruction before before.memory []
      (fullImageXchgDxArch before) before.memory := by
  exact ExecutionData.Action.transfer _ _ _ _ _ _
    (TransferBus.Action.xchg .word before (.reg .ax) (.reg .dx)
      (before.regs .ax) (before.regs .dx) before.memory before.memory before.memory
      before.memory before.memory [] [] [] []
      (SectorLisp.X86.setReg before .ax (before.regs .dx))
      (SectorLisp.X86.setReg (SectorLisp.X86.setReg before .ax (before.regs .dx)) .dx (before.regs .ax))
      trivial (OperandBus.Read.wordRegister .ax before.memory)
      (OperandBus.Read.wordRegister .dx before.memory)
      (OperandBus.Write.wordRegister .ax (before.regs .dx) before.memory)
      (OperandBus.Write.wordRegister .dx (before.regs .ax) before.memory))


/-- The first violated call-frame requirement is DX, not machine resources. -/
theorem fullImage_xchg_dx_environment_moved (before : ArchitecturalState) (environment : Ptr)
    (word : before.regs .dx=SectorLisp.X86.encodePtr environment) :
    (fullImageXchgDxArch before).regs .ax=SectorLisp.X86.encodePtr environment ∧
    (fullImageXchgDxArch before).regs .dx=before.regs .ax ∧
    (before.regs .ax≠SectorLisp.X86.encodePtr environment →
      (fullImageXchgDxArch before).regs .dx≠SectorLisp.X86.encodePtr environment) := by
  exact ⟨word,rfl,fun distinct => distinct⟩

end SlispCompiler.Correctness
