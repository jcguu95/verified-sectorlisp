import SlispCompiler.Correctness.FullImageApplyLambdaMovParse
import SlispCompiler.Correctness.FullImageQueuedPushDiEvents
import SlispCompiler.Correctness.FullImageXchgFreshEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageApplyLambdaMovData (parameters : Bool) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin {before.bus with machine := fullImageApplyLambdaMovConsumed parameters before.bus.machine} before.bus.machine.arch.memory []
def fullImageApplyLambdaMovRetired (parameters : Bool) (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles (fullImageApplyLambdaMovDecoded parameters).instruction before.bus.machine
    (fullImageApplyLambdaMovData parameters before) (fullImageApplyLambdaMovArch parameters before.bus.machine.arch)
def fullImageApplyLambdaMovReturned (parameters : Bool) (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageApplyLambdaMovRetired parameters profiles before) before.inputs

/-- Actual RAM read epochs use the original frozen source, in either queue form. -/
theorem fullCompile_apply_lambda_mov_event_step {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (parameters : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (queue : before.bus.machine.prefetch.bytes = if parameters then [] else [0x8b])
    (next : before.bus.machine.prefetch.nextOffset = if parameters then 342 else 340)
    (owner : before.bus.machine.busOwner = .cpu) (platform : environment.platform = OperandBus.ramPlatform)
    (coherent : before.world = before.bus.machine.arch.memory) (running : before.bus.machine.mode = .running)
    (noReset : before.inputs.reset = false) (previousReset : before.previousReset = false)
    (boundary : before.phase = .boundary) (idle : before.bus.cycleActive = false) (acknowledge : before.bus.acknowledge = none)
    (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags before.bus.machine.pending
      before.bus.machine.recognition before.inputs.intr = .executeNext)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageApplyLambdaMovFetchEvents parameters before.bus.machine)
        (fullImageGcReadEpochEvents (fullImageApplyLambdaMovBeats parameters before.bus.machine.arch))
        (fullImageApplyLambdaMovBeats parameters before.bus.machine.arch) before.inputs))
      (.ordinary (fullImageApplyLambdaMovReturned parameters profiles before)) := by
  cases parameters with
  | false =>
    let parsed := fullCompile_apply_lambda_mov_parsed false compiled runtime cs queue next owner
    have grant : BusControl.grantDecision (fullImageApplyLambdaMovData false before).bus before.inputs.hold = none := by
      simpa [fullImageApplyLambdaMovData,ExecutionPhases.begin,ExecutionData.beginInstruction,ExecutionData.hasLock,
        fullImageApplyLambdaMovConsumed,fullImageFreshTwoConsumed,fullImageGcPairConsumed,BusControl.grantDecision] using noGrant
    have history : EpochInput.Steps OperandBus.ramPlatform (fullImageApplyLambdaMovData false before) before.inputs
        (fullImageGcReadEpochEvents (fullImageApplyLambdaMovBeats false before.bus.machine.arch))
        (fullImageApplyLambdaMovBeats false before.bus.machine.arch) (fullImageApplyLambdaMovData false before) before.inputs :=
      fullImageRam_read_epoch (fullImageApplyLambdaMovAddress false before.bus.machine.arch) rfl noReset owner idle grant rfl
    have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs
        parsed.events (fullImageGcReadEpochEvents (fullImageApplyLambdaMovBeats false before.bus.machine.arch))
        (fullImageApplyLambdaMovBeats false before.bus.machine.arch) (fullImageApplyLambdaMovRetired false profiles before) before.inputs := by
      rw [platform,coherent]
      exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _ parsed idle acknowledge
        none _ (fullImageApplyLambdaMovData false before) (fullImageApplyLambdaMovArch false before.bus.machine.arch)
        rfl history (fullImage_apply_lambda_mov_action false profiles before.bus.machine.arch)
    have operate : InputControl.CanOperate before := by refine ⟨noReset,previousReset,?_⟩;rw [running];decide
    exact RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events _ _
      (fullImageApplyLambdaMovRetired false profiles before) before.inputs operate boundary running decision epoch)
  | true =>
    let parsed := fullCompile_apply_lambda_mov_parsed true compiled runtime cs queue next owner
    have grant : BusControl.grantDecision (fullImageApplyLambdaMovData true before).bus before.inputs.hold = none := by
      simpa [fullImageApplyLambdaMovData,ExecutionPhases.begin,ExecutionData.beginInstruction,ExecutionData.hasLock,
        fullImageApplyLambdaMovConsumed,fullImageFreshTwoConsumed,fullImageGcPairConsumed,BusControl.grantDecision] using noGrant
    have history : EpochInput.Steps OperandBus.ramPlatform (fullImageApplyLambdaMovData true before) before.inputs
        (fullImageGcReadEpochEvents (fullImageApplyLambdaMovBeats true before.bus.machine.arch))
        (fullImageApplyLambdaMovBeats true before.bus.machine.arch) (fullImageApplyLambdaMovData true before) before.inputs :=
      fullImageRam_read_epoch (fullImageApplyLambdaMovAddress true before.bus.machine.arch) rfl noReset owner idle grant rfl
    have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs
        parsed.events (fullImageGcReadEpochEvents (fullImageApplyLambdaMovBeats true before.bus.machine.arch))
        (fullImageApplyLambdaMovBeats true before.bus.machine.arch) (fullImageApplyLambdaMovRetired true profiles before) before.inputs := by
      rw [platform,coherent]
      exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _ parsed idle acknowledge
        none _ (fullImageApplyLambdaMovData true before) (fullImageApplyLambdaMovArch true before.bus.machine.arch)
        rfl history (fullImage_apply_lambda_mov_action true profiles before.bus.machine.arch)
    have operate : InputControl.CanOperate before := by refine ⟨noReset,previousReset,?_⟩;rw [running];decide
    exact RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events _ _
      (fullImageApplyLambdaMovRetired true profiles before) before.inputs operate boundary running decision epoch)

theorem fullImage_apply_lambda_mov_returned_arch (parameters : Bool) (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) :
    (fullImageApplyLambdaMovReturned parameters profiles before).bus.machine.arch = fullImageApplyLambdaMovArch parameters before.bus.machine.arch := by
  exact Retirement.finish_keeps_actual_arch (fullImageApplyLambdaMovDecoded parameters).instruction before.bus.machine
    {(fullImageApplyLambdaMovData parameters before).bus.machine with arch := fullImageApplyLambdaMovArch parameters before.bus.machine.arch}
    .completed profiles.trapSampling

theorem fullImage_apply_lambda_mov_returned_frame (parameters : Bool) (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) :
    (fullImageApplyLambdaMovReturned parameters profiles before).bus.machine.arch.memory = before.bus.machine.arch.memory ∧
    (fullImageApplyLambdaMovReturned parameters profiles before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImageApplyLambdaMovReturned parameters profiles before).bus.machine.arch.flags = before.bus.machine.arch.flags ∧
    (fullImageApplyLambdaMovReturned parameters profiles before).bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp ∧
    (fullImageApplyLambdaMovReturned parameters profiles before).bus.machine.arch.ip = before.bus.machine.arch.ip+2 ∧
    (fullImageApplyLambdaMovReturned parameters profiles before).world = before.bus.machine.arch.memory ∧
    (fullImageApplyLambdaMovReturned parameters profiles before).inputs = before.inputs := by
  refine ⟨?_,?_,?_,?_,?_,rfl,rfl⟩ <;> rw [fullImage_apply_lambda_mov_returned_arch] <;> rfl

theorem fullImage_apply_lambda_mov_returned_control (parameters : Bool) (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) :
    (fullImageApplyLambdaMovReturned parameters profiles before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageApplyLambdaMovReturned parameters profiles before).bus.machine.mode = .running ∧
    (fullImageApplyLambdaMovReturned parameters profiles before).previousReset = before.previousReset ∧
    (fullImageApplyLambdaMovReturned parameters profiles before).phase = before.phase ∧
    (fullImageApplyLambdaMovReturned parameters profiles before).bus.cycleActive = before.bus.cycleActive ∧
    (fullImageApplyLambdaMovReturned parameters profiles before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageApplyLambdaMovReturned parameters profiles before).bus.machine.locked = false ∧
    (fullImageApplyLambdaMovReturned parameters profiles before).bus.machine.pending.nmi = before.bus.machine.pending.nmi := by
  cases parameters <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_apply_lambda_mov_returned_noGrant (parameters : Bool) (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageApplyLambdaMovReturned parameters profiles before).bus
      (fullImageApplyLambdaMovReturned parameters profiles before).inputs.hold = none := by
  cases parameters <;> simpa [BusControl.grantDecision,fullImageApplyLambdaMovReturned,InputControl.afterInstruction,
    fullImageApplyLambdaMovRetired,ExecutionPhases.retire,fullImageApplyLambdaMovData,ExecutionPhases.begin,
    ExecutionData.beginInstruction,fullImageApplyLambdaMovConsumed,fullImageFreshTwoConsumed,fullImageGcPairConsumed,
    fullImageApplyLambdaMovDecoded,Retirement.finishData,Retirement.needsQueueReset,unlocked] using noGrant

theorem fullImage_apply_lambda_mov_returned_decision (parameters : Bool) (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) (noNmi : before.bus.machine.pending.nmi = false)
    (noIntr : before.inputs.intr = false) (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageApplyLambdaMovReturned parameters profiles before).bus.machine.arch.flags
      (fullImageApplyLambdaMovReturned parameters profiles before).bus.machine.pending
      (fullImageApplyLambdaMovReturned parameters profiles before).bus.machine.recognition
      (fullImageApplyLambdaMovReturned parameters profiles before).inputs.intr = .executeNext := by
  cases parameters <;> cases sampling : profiles.trapSampling
  all_goals simp [fullImageApplyLambdaMovReturned,InputControl.afterInstruction,fullImageApplyLambdaMovRetired,
    ExecutionPhases.retire,fullImageApplyLambdaMovData,ExecutionPhases.begin,ExecutionData.beginInstruction,
    fullImageApplyLambdaMovConsumed,fullImageFreshTwoConsumed,fullImageGcPairConsumed,fullImageApplyLambdaMovDecoded,
    Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,Retirement.trapAt,
    fullImageApplyLambdaMovArch,ExecutionData.advance,SectorLisp.X86.setReg,SectorLisp.X86.setIp,
    InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

end SlispCompiler.Correctness
