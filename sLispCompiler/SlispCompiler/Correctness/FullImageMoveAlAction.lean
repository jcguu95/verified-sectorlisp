import SlispCompiler.Correctness.FullImageNativeEventReady
/- Actual byte-immediate MOV AL with high AX byte preserved.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option autoImplicit false

def fullImageMoveAlDecoded (immediate : Byte) : Decoded := {
  rawPrefixes:=[],prefixAssessment:=assessPrefixes []
  instruction:=.mov .byte (.reg .al) (.immediate immediate)
  formValid:=by trivial,length:=2,remaining:=[] }
def fullImageMoveAlInstruction (immediate : Byte) : SectorLisp.X86.RuntimeCore.Instruction :=
  .moveByte (.reg .al) (.immediate immediate)
def fullImageMoveAlArch (immediate : Byte) (before : ArchitecturalState) : ArchitecturalState :=
  SectorLisp.X86.RuntimeCore.execute false (fullImageMoveAlInstruction immediate) 2 before

theorem fullImage_move_al_arch (immediate : Byte) (before : ArchitecturalState) :
    fullImageMoveAlArch immediate before=SectorLisp.X86.RuntimeCore.execute false (fullImageMoveAlInstruction immediate) 2 before := rfl

theorem fullImage_move_al_action (immediate : Byte) (profiles : ExecutionData.Profiles) (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 2 (fullImageMoveAlDecoded immediate).instruction
      before before.memory [] (fullImageMoveAlArch immediate before) before.memory := by
  exact ExecutionData.Action.transfer _ _ _ _ _ _
    (TransferBus.Action.mov .byte before (.reg .al) (.immediate immediate) immediate
      before.memory before.memory before.memory [] [] (SectorLisp.X86.writeByteReg before .al immediate)
      trivial (TransferBus.SourceRead.immediate (width:=.byte) immediate before.memory)
      (OperandBus.Write.byteRegister .al immediate before.memory))
end SlispCompiler.Correctness
