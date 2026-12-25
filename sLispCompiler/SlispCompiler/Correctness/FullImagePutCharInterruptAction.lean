import SlispCompiler.Correctness.FullImageNativeEventReady

/- Actual software INT retirement is separate from interrupt lifecycle entry.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086

def fullImagePutCharInterruptDecoded (vector : Byte) : Decoded := {
  rawPrefixes:=[],prefixAssessment:=assessPrefixes []
  instruction:=.interrupt vector,formValid:=by trivial,length:=2,remaining:=[] }
def fullImagePutCharInterruptArch (_vector : Byte) (before : ArchitecturalState) : ArchitecturalState :=
  ExecutionData.advance before before 2

theorem fullImage_put_char_interrupt_action (vector : Byte) (profiles : ExecutionData.Profiles) (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 2 (fullImagePutCharInterruptDecoded vector).instruction
      before before.memory [] (fullImagePutCharInterruptArch vector before) before.memory :=
  ExecutionData.Action.softwareInterrupt vector before before.memory

end SlispCompiler.Correctness
