import SlispCompiler.Correctness.FullImagePairlisRepeatParse
import SlispCompiler.Correctness.FullImagePairlisRestoreEvents
import SlispCompiler.Correctness.FullImageNativeJumpEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImagePairlisRepeatData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin {before.bus with machine := fullImagePairlisRepeatConsumed before.bus.machine}
    before.bus.machine.arch.memory []

def fullImagePairlisRepeatRetired (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImagePairlisRepeatDecoded.instruction before.bus.machine
    (fullImagePairlisRepeatData before) (SectorLisp.X86.setIp before.bus.machine.arch (before.bus.machine.arch.ip+2+0xffe9))

def fullImagePairlisRepeatReturned (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImagePairlisRepeatRetired profiles before) before.inputs

theorem fullCompile_pairlis_repeat_event_step {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (platform : environment.platform=OperandBus.ramPlatform)
    (quiet : FullImagePairlisQueuedQuiet before before 0xeb 365 366) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImagePairlisRepeatEvents before.bus.machine) [] [] before.inputs))
      (.ordinary (fullImagePairlisRepeatReturned profiles before)) := by
  let parsed := fullCompile_pairlis_repeat_parsed compiled runtime cs quiet.queue quiet.cursor quiet.owner
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs
      parsed.events [] [] (fullImagePairlisRepeatRetired profiles before) before.inputs := by
    rw [platform,quiet.world]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs [] parsed quiet.idle quiet.acknowledge
      none [] (fullImagePairlisRepeatData before)
      (SectorLisp.X86.setIp before.bus.machine.arch (before.bus.machine.arch.ip+2+0xffe9)) rfl
      (EpochInput.Steps.refl _ _ quiet.noReset) (ExecutionData.Action.jump _ _ _ _ _ _
        (JumpBus.Action.nearRelative before.bus.machine.arch before.bus.machine.arch.memory 0xffe9))
  have canOperate : InputControl.CanOperate before := by
    refine ⟨quiet.noReset,quiet.previousReset,?_⟩; rw [quiet.running]; decide
  exact RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events [] []
    (fullImagePairlisRepeatRetired profiles before) before.inputs canOperate quiet.boundary quiet.running quiet.decision epoch)

theorem fullCompile_pairlis_repeat_returned_core {text : String} {image : Image}
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text=.ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip=365) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImagePairlisRepeatReturned profiles before).bus.machine.arch :=
  fullCompile_pairlis_site_core .repeat false compiled runtime cs entry

theorem fullImage_pairlis_repeat_returned_frame (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (entry : before.bus.machine.arch.ip=365) :
    (fullImagePairlisRepeatReturned profiles before).bus.machine.arch.ip=344 ∧
    (fullImagePairlisRepeatReturned profiles before).bus.machine.prefetch.bytes=[] ∧
    (fullImagePairlisRepeatReturned profiles before).bus.machine.prefetch.nextOffset=344 ∧
    (fullImagePairlisRepeatReturned profiles before).bus.machine.arch.regs=before.bus.machine.arch.regs ∧
    (fullImagePairlisRepeatReturned profiles before).bus.machine.arch.segments=before.bus.machine.arch.segments ∧
    (fullImagePairlisRepeatReturned profiles before).bus.machine.arch.memory=before.bus.machine.arch.memory ∧
    (fullImagePairlisRepeatReturned profiles before).bus.machine.arch.flags=before.bus.machine.arch.flags := by
  have ip : before.bus.machine.arch.ip+2+0xffe9=(344 : Word) := by rw [entry];rfl
  simp only [fullImagePairlisRepeatReturned, InputControl.afterInstruction, fullImagePairlisRepeatRetired,
    ExecutionPhases.retire, Retirement.finishData, Retirement.needsQueueReset, fullImagePairlisRepeatDecoded,
    Prefetch.reinitialize, SectorLisp.X86.setIp, fullImagePairlisRepeatData, ExecutionPhases.begin,
    ExecutionData.beginInstruction, fullImagePairlisRepeatConsumed, fullImageFreshByteConsumed,
    fullImagePairlisRepeatInitial, Prefetch.consume]
  refine ⟨ip,?_,ip,?_,?_,?_,?_⟩
  · rfl
  · funext register; cases register <;> rfl
  · funext segment; cases segment <;> rfl
  · rfl
  · rfl

theorem fullImage_pairlis_repeat_returned_decision (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) (noNmi : before.bus.machine.pending.nmi = false)
    (noIntr : before.inputs.intr = false) (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImagePairlisRepeatReturned profiles before).bus.machine.arch.flags
      (fullImagePairlisRepeatReturned profiles before).bus.machine.pending
      (fullImagePairlisRepeatReturned profiles before).bus.machine.recognition
      (fullImagePairlisRepeatReturned profiles before).inputs.intr = .executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImagePairlisRepeatReturned,InputControl.afterInstruction,ExecutionPhases.retire,fullImagePairlisRepeatRetired,fullImagePairlisRepeatData,
      ExecutionPhases.begin,ExecutionData.beginInstruction,fullImagePairlisRepeatConsumed,fullImagePairlisRepeatInitial,fullImageFreshByteConsumed,Prefetch.consume,fullImagePairlisRepeatDecoded,
      Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,Retirement.trapAt,
      Prefetch.reinitialize,SectorLisp.X86.setIp,InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

theorem fullImage_pairlis_repeat_returned_noGrant (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImagePairlisRepeatReturned profiles before).bus
      (fullImagePairlisRepeatReturned profiles before).inputs.hold = none := by
  simpa [BusControl.grantDecision,fullImagePairlisRepeatReturned,InputControl.afterInstruction,ExecutionPhases.retire,fullImagePairlisRepeatRetired,
    fullImagePairlisRepeatDecoded,Retirement.finishData,Retirement.needsQueueReset,Prefetch.reinitialize,
    fullImagePairlisRepeatData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImagePairlisRepeatConsumed,fullImagePairlisRepeatInitial,fullImageFreshByteConsumed,Prefetch.consume,unlocked] using noGrant

end SlispCompiler.Correctness
