import SlispCompiler.Correctness.FullImageGcRetEventBridge
import SlispCompiler.Correctness.FullImageAssocCode
import SlispCompiler.Correctness.FullImageNativeEventReady

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- Consumes the C3 left by the genuine MOV385 operand refill. -/
def fullImageAssocRetConsumed (machine : Machine) : Machine := Prefetch.consume machine [] .firstByte

def fullImage_assoc_ret_parsed (machine : Machine) (queued : machine.prefetch.bytes=[0xc3]) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageAssocRetConsumed machine) machine.arch.memory machine.arch.memory := {
  events := [.consumed true 0xc3]
  bytes := [0xc3]
  decoded := fullImageGcRetDecoded
  actualParse := rfl
  exhausted := rfl
  read := PrefetchBus.ReadBytes.consume true machine _ _ _ 0xc3 [] [] [] queued (PrefetchBus.ReadBytes.done false _ _) }

def fullImageAssocRetData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin {before.bus with machine:=fullImageAssocRetConsumed before.bus.machine} before.bus.machine.arch.memory []
def fullImageAssocRetRetired (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImageGcRetDecoded.instruction before.bus.machine (fullImageAssocRetData before) (fullImageGcRetArch before.bus.machine.arch)
def fullImageAssocRetReturned (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageAssocRetRetired profiles before) before.inputs

/-- One actual queued RET consumes no fabricated fetch, reads real SS:SP,
returns and flushes prefetch; Core provenance is original compiler byte387. -/
theorem fullCompile_assoc_ret_events {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImagePairlisQueuedQuiet before before 0xc3 387 388) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction [.consumed true 0xc3]
        (fullImageGcReadEpochEvents (fullImageGcStackReadBeats before.bus.machine.arch))
        (fullImageGcStackReadBeats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImageAssocRetReturned profiles before)) ∧
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageAssocRetReturned profiles before).bus.machine.arch := by
  let parsed := fullImage_assoc_ret_parsed before.bus.machine quiet.queue
  have grant : BusControl.grantDecision (fullImageAssocRetData before).bus before.inputs.hold=none := by
    simpa [fullImageAssocRetData,ExecutionPhases.begin,ExecutionData.beginInstruction,ExecutionData.hasLock,
      fullImageAssocRetConsumed,Prefetch.consume,BusControl.grantDecision] using quiet.noGrant
  have history := fullImageGcStack_read_epoch (before:=fullImageAssocRetData before) (inputs:=before.inputs)
    rfl quiet.noReset quiet.owner quiet.idle grant rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents (fullImageGcStackReadBeats before.bus.machine.arch))
      (fullImageGcStackReadBeats before.bus.machine.arch) (fullImageAssocRetRetired profiles before) before.inputs := by
    rw [platform,quiet.world]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _ parsed quiet.idle quiet.acknowledge
      none _ (fullImageAssocRetData before) (fullImageGcRetArch before.bus.machine.arch) rfl history
      (fullImageGc_ret_action profiles before.bus.machine.arch)
  have operate : InputControl.CanOperate before := by refine ⟨quiet.noReset,quiet.previousReset,?_⟩;rw [quiet.running];decide
  have run : RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction parsed.events _ _ before.inputs)) (.ordinary (fullImageAssocRetReturned profiles before)) :=
    RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events _ _ (fullImageAssocRetRetired profiles before)
      before.inputs operate quiet.boundary quiet.running quiet.decision epoch)
  have core : SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageAssocRetReturned profiles before).bus.machine.arch :=
    fullCompile_assoc_site_core .ret compiled runtime cs quiet.entry
  exact ⟨run,core⟩

end SlispCompiler.Correctness
