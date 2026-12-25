import SlispCompiler.Correctness.FullImageGcCallEventBridge

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- Every direct near CALL pushes the actual decoded next IP. -/
def fullImageRamNearCallArch (displacement : Word) (before : ArchitecturalState) : ArchitecturalState :=
  SectorLisp.X86.execute (.callRelative displacement) 3 before

theorem fullImageRam_nearCall_action (profiles : ExecutionData.Profiles) (displacement : Word) (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 3 (.callNear (.relative displacement))
      before before.memory (fullImageGcCallBeats before) ((fullImageRamNearCallArch displacement before))
      (fullImageGcCallWorld before) := by
  let prepared := CallBus.prepare before (before.ip+3)
  let pushed := StackBus.afterPush OperandBus.ramPlatform prepared (fullImageGcCallWorld before)
  have push : StackBus.PushWord OperandBus.ramPlatform prepared before.memory (before.ip+3)
      (fullImageGcCallBeats before) pushed (fullImageGcCallWorld before) :=
    StackBus.PushWord.bus prepared before.memory (fullImageGcCallWorld before) (before.ip+3)
      (fullImageGcCallBeats before) rfl
      (fullImageRam_writeWord before.memory (fullImageGcCallAddress before) (before.ip+3))
  have data := CallBus.Action.nearDirect (selected := none) before pushed before.memory (fullImageGcCallWorld before)
    displacement (fullImageGcCallBeats before) push
  simpa [fullImageRamNearCallArch,pushed,prepared,StackBus.afterPush,
    CallBus.prepare,OperandBus.ramPlatform,SectorLisp.X86.execute,SectorLisp.X86.setReg,
    SectorLisp.X86.setIp,SectorLisp.X86.storeWord,SectorLisp.X86.setMemory,fullImageGcCallWorld,fullImageGcCallAddress,
    ControlFlow.nextIP] using
    (ExecutionData.Action.call (profiles := profiles) (selected := none) (length := 3) _ _ _ _ _ _ data)

end SlispCompiler.Correctness
