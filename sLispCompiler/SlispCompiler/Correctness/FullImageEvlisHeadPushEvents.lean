import SlispCompiler.Correctness.FullImageEvlisHeadPushParse
import SlispCompiler.Correctness.FullImageEvlisHeadPushResources
import SlispCompiler.Correctness.FullImageEvalGuardCpuSteps
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

def fullImageEvlisHeadPushData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin {before.bus with machine:=fullImageGcPairConsumed before.bus.machine 228 0x8b31} before.bus.machine.arch.memory []
def fullImageEvlisHeadPushWritten (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ⟨.data,ExecutionPhases.refreshed OperandBus.ramPlatform (fullImageEvlisHeadPushData before).bus
    (fullImageGcFreshPushWorld before.bus.machine.arch),fullImageGcFreshPushWorld before.bus.machine.arch⟩
def fullImageEvlisHeadPushRetired (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImageEvlisHeadPushDecoded.instruction before.bus.machine
    (fullImageEvlisHeadPushWritten before) (gcFresh308After before.bus.machine.arch)
def fullImageEvlisHeadPushReturned (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageEvlisHeadPushRetired profiles before) before.inputs

theorem fullCompile_evlis_head_push_events {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {limit reserve : Nat} {localEnvironment : Ptr}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image) (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImagePairlisQueuedQuiet before before 0xff 227 228) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageGcPairEvents before.bus.machine 228 0xff 0x8b31)
        (fullImageGcReadEpochEvents (fullImageGcFreshPushReads before.bus.machine.arch) ++fullImageGcReadEpochEvents (fullImageGcFreshPushWrites before.bus.machine.arch))
        (fullImageGcFreshPushReads before.bus.machine.arch++fullImageGcFreshPushWrites before.bus.machine.arch) before.inputs))
      (.ordinary (fullImageEvlisHeadPushReturned profiles before)) ∧
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageEvlisHeadPushReturned profiles before).bus.machine.arch := by
  let parsed := fullCompile_evlis_head_push_parsed compiled pre.runtimeWrites pre.codeSegment quiet.queue quiet.cursor quiet.owner
  have grant : BusControl.grantDecision (fullImageEvlisHeadPushData before).bus before.inputs.hold=none := by
    simpa [fullImageEvlisHeadPushData,ExecutionPhases.begin,ExecutionData.beginInstruction,ExecutionData.hasLock,
      fullImageGcPairConsumed,BusControl.grantDecision] using quiet.noGrant
  have history := fullImageGc_fresh_push_epoch (before:=fullImageEvlisHeadPushData before) rfl quiet.noReset quiet.owner quiet.idle grant rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents (fullImageGcFreshPushReads before.bus.machine.arch) ++fullImageGcReadEpochEvents (fullImageGcFreshPushWrites before.bus.machine.arch))
      (fullImageGcFreshPushReads before.bus.machine.arch++fullImageGcFreshPushWrites before.bus.machine.arch)
      (fullImageEvlisHeadPushRetired profiles before) before.inputs := by
    rw [platform,quiet.world]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _ parsed quiet.idle quiet.acknowledge
      none _ (fullImageEvlisHeadPushWritten before) (gcFresh308After before.bus.machine.arch) rfl history
      (fullImageGc_fresh_push_action profiles before.bus.machine.arch)
  have operate : InputControl.CanOperate before := by refine ⟨quiet.noReset,quiet.previousReset,?_⟩;rw [quiet.running];decide
  have run := RunControl.Step.ordinary (haltProfile:=haltProfile) (waitProfile:=waitProfile) _ _ _ (InputControl.Step.instruction before parsed.events _ _ (fullImageEvlisHeadPushRetired profiles before)
      before.inputs operate quiet.boundary quiet.running quiet.decision epoch)
  have arch : (fullImageEvlisHeadPushReturned profiles before).bus.machine.arch=gcFresh308After before.bus.machine.arch := rfl
  have core : SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageEvlisHeadPushReturned profiles before).bus.machine.arch := by
    rw [arch]
    exact runtimeOriginalWindow_evlisPrelude_step_227 (fullCompile_evlisPrelude_originalWindow compiled pre.runtimeWrites) pre.codeSegment quiet.entry
  exact ⟨run,core⟩
end SlispCompiler.Correctness
