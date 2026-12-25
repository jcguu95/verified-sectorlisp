import SlispCompiler.Correctness.FullImageAssocMovParse
import SlispCompiler.Correctness.FullImageNativeEventReady

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageAssocMovData (tail : Bool) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin {before.bus with machine := fullImageAssocMovConsumed tail before.bus.machine} before.bus.machine.arch.memory []
def fullImageAssocMovRetired (tail : Bool) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles (fullImageAssocMovDecoded tail).instruction before.bus.machine
    (fullImageAssocMovData tail before) (fullImageAssocMovArch tail before.bus.machine.arch)
def fullImageAssocMovReturned (tail : Bool) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageAssocMovRetired tail profiles before) before.inputs

theorem fullImage_assoc_mov_returned_arch (tail : Bool) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImageAssocMovReturned tail profiles before).bus.machine.arch = fullImageAssocMovArch tail before.bus.machine.arch := by
  exact Retirement.finish_keeps_actual_arch (fullImageAssocMovDecoded tail).instruction before.bus.machine
    {(fullImageAssocMovData tail before).bus.machine with arch := fullImageAssocMovArch tail before.bus.machine.arch} .completed profiles.trapSampling

/-- Genuine aligned opcode/ModRM refills and original DS-address
RAM reads construct actual MOV376 or MOV378 on the SAME event/Core state. -/
theorem fullCompile_assoc_mov_events {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (tail : Bool) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (platform : environment.platform = OperandBus.ramPlatform)
    (entry : before.bus.machine.arch.ip=fullImageAssocMovCursor tail)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageAssocMovFetchEvents tail before.bus.machine)
        (fullImageGcReadEpochEvents (fullImageAssocMovBeats tail before.bus.machine.arch))
        (fullImageAssocMovBeats tail before.bus.machine.arch) before.inputs))
      (.ordinary (fullImageAssocMovReturned tail profiles before)) ∧
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageAssocMovReturned tail profiles before).bus.machine.arch ∧
    (fullImageAssocMovReturned tail profiles before).bus.machine.arch = SectorLisp.X86.FullCore.execute
      (SectorLisp.X86.assocSiteInstruction (fullImageAssocMovSite tail)) 2 before.bus.machine.arch := by
  let parsed := fullCompile_assoc_mov_parsed tail compiled runtime cs quiet.queue (quiet.cursor.trans entry) quiet.owner
  have decoded : parsed.decoded = fullImageAssocMovDecoded tail := by cases tail <;> rfl
  have prefixes : parsed.decoded.rawPrefixes = [] := by cases tail <;> rfl
  have decodedLength : parsed.decoded.length = 2 := by cases tail <;> rfl
  have grant : BusControl.grantDecision (fullImageAssocMovData tail before).bus before.inputs.hold = none := by
    simpa [fullImageAssocMovData,ExecutionPhases.begin,ExecutionData.beginInstruction,ExecutionData.hasLock,
      fullImageAssocMovConsumed,fullImageFreshTwoConsumed,BusControl.grantDecision] using quiet.noGrant
  have history := fullImageRam_read_epoch (before := fullImageAssocMovData tail before)
    (fullImageAssocMovAddress tail before.bus.machine.arch) rfl quiet.noReset quiet.owner quiet.idle grant rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents (fullImageAssocMovBeats tail before.bus.machine.arch))
      (fullImageAssocMovBeats tail before.bus.machine.arch) (fullImageAssocMovRetired tail profiles before) before.inputs := by
    rw [platform,quiet.world]
    simpa only [decoded,fullImageAssocMovRetired] using InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs
      (fullImageGcReadEpochEvents (fullImageAssocMovBeats tail before.bus.machine.arch)) parsed quiet.idle quiet.acknowledge
      none (fullImageAssocMovBeats tail before.bus.machine.arch) (fullImageAssocMovData tail before) (fullImageAssocMovArch tail before.bus.machine.arch)
      (by rw [decoded];rfl) (by simpa [prefixes,fullImageAssocMovData,fullImageAssocMovBeats,ExecutionPhases.begin,
        ExecutionData.beginInstruction,fullImageAssocMovConsumed,fullImageFreshTwoConsumed] using history)
      (by rw [decodedLength,decoded];exact fullImage_assoc_mov_action tail profiles before.bus.machine.arch)
  have operate : InputControl.CanOperate before := by refine ⟨quiet.noReset,quiet.previousReset,?_⟩;rw [quiet.running];decide
  have run : RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction parsed.events _ _ before.inputs)) (.ordinary (fullImageAssocMovReturned tail profiles before)) :=
    RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events _ _ (fullImageAssocMovRetired tail profiles before)
      before.inputs operate quiet.boundary quiet.running quiet.decision epoch)
  have same := (fullImage_assoc_mov_returned_arch tail profiles before).trans (fullImage_assoc_mov_arch tail before.bus.machine.arch)
  have core : SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageAssocMovReturned tail profiles before).bus.machine.arch := by
    rw [same]
    have length : SectorLisp.X86.assocSiteLength (fullImageAssocMovSite tail) = 2 := by cases tail <;> rfl
    simpa only [length] using fullCompile_assoc_site_core (fullImageAssocMovSite tail) compiled runtime cs
      (by cases tail <;> exact entry)
  have fetch : parsed.events = fullImageAssocMovFetchEvents tail before.bus.machine := by cases tail <;> rfl
  rw [fetch] at run
  exact ⟨run,core,same⟩

theorem fullImage_assoc_mov_noGrant (tail : Bool) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false) (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageAssocMovReturned tail profiles before).bus
      (fullImageAssocMovReturned tail profiles before).inputs.hold = none := by
  simpa [BusControl.grantDecision,fullImageAssocMovReturned,InputControl.afterInstruction,fullImageAssocMovRetired,
    ExecutionPhases.retire,fullImageAssocMovData,ExecutionPhases.begin,ExecutionData.beginInstruction,
    fullImageAssocMovConsumed,fullImageFreshTwoConsumed,fullImageAssocMovDecoded,Retirement.finishData,
    Retirement.needsQueueReset,unlocked] using noGrant

theorem fullImage_assoc_mov_decision (tail : Bool) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageAssocMovReturned tail profiles before).bus.machine.arch.flags
      (fullImageAssocMovReturned tail profiles before).bus.machine.pending
      (fullImageAssocMovReturned tail profiles before).bus.machine.recognition
      (fullImageAssocMovReturned tail profiles before).inputs.intr = .executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImageAssocMovReturned,InputControl.afterInstruction,fullImageAssocMovRetired,ExecutionPhases.retire,
      fullImageAssocMovData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageAssocMovConsumed,
      fullImageFreshTwoConsumed,fullImageAssocMovDecoded,fullImageAssocMovArch,ExecutionData.advance,
      SectorLisp.X86.setReg,SectorLisp.X86.setIp,Retirement.finishData,Retirement.needsQueueReset,
      Retirement.internalFor,Retirement.windowFor,Retirement.trapAt,InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

/-- Either MOV leaves a fresh natural boundary at the next actual Assoc site. -/
theorem fullImage_assoc_mov_quiet (tail : Bool) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (entry : before.bus.machine.arch.ip=fullImageAssocMovCursor tail)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    FullImageGcRecursiveEventQuiet before (fullImageAssocMovReturned tail profiles before) := by
  have cursor : (fullImageAssocMovReturned tail profiles before).bus.machine.prefetch.nextOffset=
      (fullImageAssocMovReturned tail profiles before).bus.machine.arch.ip := by
    rw [fullImage_assoc_mov_returned_arch]
    change fullImageAssocMovCursor tail+2=before.bus.machine.arch.ip+2
    rw [entry]
  exact ⟨rfl,rfl,rfl,cursor,quiet.owner,rfl,quiet.noReset,quiet.previousReset,quiet.boundary,quiet.idle,quiet.acknowledge,rfl,
    quiet.noNmi,quiet.noIntr,quiet.noTrap,fullImage_assoc_mov_noGrant tail profiles before quiet.unlocked quiet.noGrant,
    fullImage_assoc_mov_decision tail profiles before quiet.noNmi quiet.noIntr quiet.noTrap⟩

end SlispCompiler.Correctness
