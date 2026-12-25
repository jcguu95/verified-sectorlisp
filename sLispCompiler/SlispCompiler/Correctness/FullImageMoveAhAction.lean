import SlispCompiler.Correctness.FullImageNativeEventReady
/- Actual byte-immediate MOV AH with low AX byte preserved.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option autoImplicit false

def fullImageMoveAhDecoded (immediate : Byte) : Decoded := {
  rawPrefixes:=[],prefixAssessment:=assessPrefixes []
  instruction:=.mov .byte (.reg .ah) (.immediate immediate)
  formValid:=by trivial,length:=2,remaining:=[] }
def fullImageMoveAhInstruction (immediate : Byte) : SectorLisp.X86.RuntimeCore.Instruction :=
  .moveByte (.reg .ah) (.immediate immediate)
def fullImageMoveAhArch (immediate : Byte) (before : ArchitecturalState) : ArchitecturalState :=
  SectorLisp.X86.RuntimeCore.execute false (fullImageMoveAhInstruction immediate) 2 before

theorem fullImage_move_ah_arch (immediate : Byte) (before : ArchitecturalState) :
    fullImageMoveAhArch immediate before=SectorLisp.X86.RuntimeCore.execute false (fullImageMoveAhInstruction immediate) 2 before := rfl

theorem fullImage_move_ah_action (immediate : Byte) (profiles : ExecutionData.Profiles) (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 2 (fullImageMoveAhDecoded immediate).instruction
      before before.memory [] (fullImageMoveAhArch immediate before) before.memory := by
  exact ExecutionData.Action.transfer _ _ _ _ _ _
    (TransferBus.Action.mov .byte before (.reg .ah) (.immediate immediate) immediate
      before.memory before.memory before.memory [] [] (SectorLisp.X86.writeByteReg before .ah immediate)
      trivial (TransferBus.SourceRead.immediate (width:=.byte) immediate before.memory)
      (OperandBus.Write.byteRegister .ah immediate before.memory))
end SlispCompiler.Correctness
