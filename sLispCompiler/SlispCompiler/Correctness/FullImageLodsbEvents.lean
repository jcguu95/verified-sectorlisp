import SlispCompiler.Correctness.FullImageLodsbAction
import SlispCompiler.Correctness.FullImageGcStackRead
import SlispCompiler.Correctness.FullImageNativeEventReady

/- Real LODSB instruction fetch, data read cycle, action and retirement.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

def fullImageLodsbData (before : InputControl.State Memory) :=
  ExecutionPhases.begin {before.bus with machine:=fullImageFreshByteConsumed true before.bus.machine} before.bus.machine.arch.memory []
def fullImageLodsbRetired (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :=
  ExecutionPhases.retire profiles fullImageLodsbDecoded.instruction before.bus.machine (fullImageLodsbData before)
    (fullImageLodsbArch before.bus.machine.arch)
def fullImageLodsbReturned (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :=
  InputControl.afterInstruction before (fullImageLodsbRetired profiles before) before.inputs

theorem fullImage_lodsb_event_step
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (fresh : before.bus.machine.prefetch.bytes=[])
    (actual : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine)=0xac)
    (forward : before.bus.machine.arch.flags.direction=false)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageFreshByteEvents true before.bus.machine 0xac)
        (fullImageGcReadEpochEvents [fullImageLodsbBeat before.bus.machine.arch])
        [fullImageLodsbBeat before.bus.machine.arch] before.inputs))
      (.ordinary (fullImageLodsbReturned profiles before)) := by
  let parsed : ExecutionData.Parsed OperandBus.ramPlatform before.bus.machine
      (fullImageFreshByteConsumed true before.bus.machine) before.bus.machine.arch.memory before.bus.machine.arch.memory :=
    {events:=fullImageFreshByteEvents true before.bus.machine 0xac,bytes:=[0xac],decoded:=fullImageLodsbDecoded,
      actualParse:=rfl,exhausted:=rfl,read:=fullImage_fresh_byte_read true before.bus.machine 0xac fresh actual ready.owner}
  have grant : BusControl.grantDecision (fullImageLodsbData before).bus before.inputs.hold=none := by
    simpa [fullImageLodsbData,ExecutionPhases.begin,ExecutionData.beginInstruction,ExecutionData.hasLock,
      fullImageFreshByteConsumed,BusControl.grantDecision] using ready.noGrant
  have history : EpochInput.Steps OperandBus.ramPlatform (fullImageLodsbData before) before.inputs
      (fullImageGcReadEpochEvents [fullImageLodsbBeat before.bus.machine.arch])
      [fullImageLodsbBeat before.bus.machine.arch] (fullImageLodsbData before) before.inputs :=
    fullImageGcReadBeat_epoch rfl ready.noReset ready.owner ready.idle grant rfl (BusAccess.RamStep.readByte _ _)
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs
      parsed.events (fullImageGcReadEpochEvents [fullImageLodsbBeat before.bus.machine.arch])
      [fullImageLodsbBeat before.bus.machine.arch] (fullImageLodsbRetired profiles before) before.inputs := by
    rw [platform,ready.world]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _ parsed ready.idle ready.acknowledge
      none _ (fullImageLodsbData before) (fullImageLodsbArch before.bus.machine.arch) rfl history
      (fullImage_lodsb_action profiles before.bus.machine.arch forward)
  have operate : InputControl.CanOperate before := ⟨ready.noReset,ready.previousReset,by rw [ready.running];decide⟩
  exact .ordinary _ _ _ (InputControl.Step.instruction before parsed.events _ _ (fullImageLodsbRetired profiles before)
    before.inputs operate ready.boundary ready.running ready.decision epoch)

theorem fullImage_lodsb_returned_arch (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImageLodsbReturned profiles before).bus.machine.arch=fullImageLodsbArch before.bus.machine.arch := rfl

theorem fullImage_lodsb_returned_ready (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (ready : FullImageNativeEventReady before before) : FullImageNativeEventReady before (fullImageLodsbReturned profiles before) := by
  have noGrant : BusControl.grantDecision (fullImageLodsbReturned profiles before).bus before.inputs.hold=none := by
    simpa [BusControl.grantDecision,fullImageLodsbReturned,InputControl.afterInstruction,fullImageLodsbRetired,
      ExecutionPhases.retire,fullImageLodsbData,ExecutionPhases.begin,ExecutionData.beginInstruction,
      fullImageFreshByteConsumed,fullImageLodsbDecoded,Retirement.finishData,Retirement.needsQueueReset,ready.unlocked] using ready.noGrant
  have decision : InterruptControl.chooseBoundary (fullImageLodsbReturned profiles before).bus.machine.arch.flags
      (fullImageLodsbReturned profiles before).bus.machine.pending (fullImageLodsbReturned profiles before).bus.machine.recognition
      before.inputs.intr=.executeNext := by
    cases sampling : profiles.trapSampling <;>
      simp [fullImageLodsbReturned,InputControl.afterInstruction,fullImageLodsbRetired,ExecutionPhases.retire,fullImageLodsbData,
        ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageFreshByteConsumed,fullImageLodsbDecoded,
        Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,Retirement.trapAt,
        fullImageLodsbArch,ExecutionData.advance,SectorLisp.X86.lodsbData,SectorLisp.X86.writeByteReg,
        SectorLisp.X86.setIp,SectorLisp.X86.setReg,InterruptControl.chooseBoundary,sampling,ready.noNmi,ready.noIntr,ready.noTrap]
  exact ⟨rfl,rfl,ready.owner,rfl,ready.noReset,ready.previousReset,ready.boundary,ready.idle,ready.acknowledge,
    rfl,ready.noNmi,ready.noIntr,ready.noTrap,noGrant,decision⟩

end SlispCompiler.Correctness
