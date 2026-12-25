import SlispCompiler.Correctness.FullImageIretRam
import SlispCompiler.Correctness.FullImageFreshByteRead

/- A real CF fetch, three stack-read epochs, IRET action and queue flush.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

namespace FullImageIret

def decoded : Decoded := {rawPrefixes:=[],prefixAssessment:=assessPrefixes [],instruction:=.iret,formValid:=by decide,length:=1,remaining:=[]}

def data (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin {before.bus with machine:=fullImageFreshByteConsumed true before.bus.machine} before.bus.machine.arch.memory []

def retired (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :=
  ExecutionPhases.retire profiles .iret before.bus.machine (data before) (completed before.bus.machine.arch).arch

def returned (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :=
  InputControl.afterInstruction before (retired profiles before) before.inputs

theorem event_step {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (platform : environment.platform=OperandBus.ramPlatform)
    (quiet : FullImageGcRecursiveEventQuiet before before)
    (actual : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine)=0xcf) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageFreshByteEvents true before.bus.machine 0xcf)
        (fullImageGcReadEpochEvents (beats before.bus.machine.arch)) (beats before.bus.machine.arch) before.inputs))
      (.ordinary (returned profiles before)) := by
  let parsed : ExecutionData.Parsed OperandBus.ramPlatform before.bus.machine
      (fullImageFreshByteConsumed true before.bus.machine) before.bus.machine.arch.memory before.bus.machine.arch.memory :=
    {events:=fullImageFreshByteEvents true before.bus.machine 0xcf,bytes:=[0xcf],decoded:=decoded,actualParse:=rfl,exhausted:=rfl,
     read:=fullImage_fresh_byte_read true before.bus.machine 0xcf quiet.queue actual quiet.owner}
  have grant : BusControl.grantDecision (data before).bus before.inputs.hold=none := by
    simpa [data,ExecutionPhases.begin,ExecutionData.beginInstruction,ExecutionData.hasLock,fullImageFreshByteConsumed,BusControl.grantDecision] using quiet.noGrant
  have first := fullImageRam_read_epoch (before:=data before) (IretBus.stackAddress (initial before.bus.machine.arch).arch)
    rfl quiet.noReset quiet.owner quiet.idle grant rfl
  have second := fullImageRam_read_epoch (before:=data before) (IretBus.stackAddress (poppedIP before.bus.machine.arch).arch)
    rfl quiet.noReset quiet.owner quiet.idle grant rfl
  have third := fullImageRam_read_epoch (before:=data before) (IretBus.stackAddress (poppedCS before.bus.machine.arch).arch)
    rfl quiet.noReset quiet.owner quiet.idle grant rfl
  have history : EpochInput.Steps OperandBus.ramPlatform (data before) before.inputs
      (fullImageGcReadEpochEvents (beats before.bus.machine.arch)) (beats before.bus.machine.arch) (data before) before.inputs := by
    simpa only [beats,ipBeats,csBeats,flagsBeats,
      show (data before).bus.machine.arch.memory=before.bus.machine.arch.memory by rfl,
      show (initial before.bus.machine.arch).world=before.bus.machine.arch.memory by rfl,
      show (poppedIP before.bus.machine.arch).world=before.bus.machine.arch.memory by rfl,
      show (poppedCS before.bus.machine.arch).world=before.bus.machine.arch.memory by rfl,fullImageGcReadEpochEvents,List.map_append,List.flatMap_append,List.append_assoc] using
      fullImageGcEpoch_append (fullImageGcEpoch_append first second) third
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs
      parsed.events (fullImageGcReadEpochEvents (beats before.bus.machine.arch)) (beats before.bus.machine.arch)
      (retired profiles before) before.inputs := by
    rw [platform,quiet.world]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _ parsed quiet.idle quiet.acknowledge
      none _ (data before) (completed before.bus.machine.arch).arch rfl history (action profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := ⟨quiet.noReset,quiet.previousReset,by rw [quiet.running];decide⟩
  exact .ordinary _ _ _ (InputControl.Step.instruction before parsed.events _ _ (retired profiles before) before.inputs canOperate quiet.boundary quiet.running quiet.decision epoch)

theorem returned_frame (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (returned profiles before).bus.machine.arch=SectorLisp.X86.iretData before.bus.machine.arch ∧
    (returned profiles before).world=(returned profiles before).bus.machine.arch.memory ∧
    (returned profiles before).inputs=before.inputs ∧
    (returned profiles before).phase=before.phase ∧
    (returned profiles before).bus.machine.prefetch.bytes=[] ∧
    (returned profiles before).bus.machine.prefetch.nextOffset=(returned profiles before).bus.machine.arch.ip := by
  refine ⟨?_,rfl,rfl,rfl,rfl,rfl⟩
  exact completed_arch before.bus.machine.arch

end FullImageIret
end SlispCompiler.Correctness
