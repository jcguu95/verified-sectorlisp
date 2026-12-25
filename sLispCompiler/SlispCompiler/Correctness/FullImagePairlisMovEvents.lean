import SlispCompiler.Correctness.FullImagePairlisMovParse
import SlispCompiler.Correctness.FullImagePairlisPushResources

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImagePairlisMovData (arguments : Bool) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin {before.bus with machine := fullImagePairlisMovConsumed arguments before.bus.machine} before.bus.machine.arch.memory []
def fullImagePairlisMovRetired (arguments : Bool) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles (fullImagePairlisMovDecoded arguments).instruction before.bus.machine
    (fullImagePairlisMovData arguments before) (fullImagePairlisMovArch arguments before.bus.machine.arch)
def fullImagePairlisMovReturned (arguments : Bool) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImagePairlisMovRetired arguments profiles before) before.inputs

theorem fullImage_pairlis_mov_returned_arch (arguments : Bool) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImagePairlisMovReturned arguments profiles before).bus.machine.arch = fullImagePairlisMovArch arguments before.bus.machine.arch := by
  exact Retirement.finish_keeps_actual_arch (fullImagePairlisMovDecoded arguments).instruction before.bus.machine
    {(fullImagePairlisMovData arguments before).bus.machine with arch := fullImagePairlisMovArch arguments before.bus.machine.arch} .completed profiles.trapSampling

/-- Genuine queued8B, aligned ModRM/next-opcode refill and original-address
RAM read construct either MOV351 or MOV353 on the SAME event/Core state. -/
theorem fullCompile_pairlis_mov_events {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (arguments : Bool) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (platform : environment.platform = OperandBus.ramPlatform)
    (quiet : FullImagePairlisQueuedQuiet before before 0x8b (if arguments then 353 else 351) (fullImagePairlisMovCursor arguments)) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImagePairlisMovFetchEvents arguments before.bus.machine)
        (fullImageGcReadEpochEvents (fullImagePairlisMovBeats arguments before.bus.machine.arch))
        (fullImagePairlisMovBeats arguments before.bus.machine.arch) before.inputs))
      (.ordinary (fullImagePairlisMovReturned arguments profiles before)) ∧
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImagePairlisMovReturned arguments profiles before).bus.machine.arch ∧
    (fullImagePairlisMovReturned arguments profiles before).bus.machine.arch = SectorLisp.X86.RuntimeCore.execute false
      (SectorLisp.X86.pairlisSiteInstruction (fullImagePairlisMovSite arguments)) 2 before.bus.machine.arch := by
  let parsed := fullCompile_pairlis_mov_parsed arguments compiled runtime cs quiet.queue quiet.cursor quiet.owner
  have decoded : parsed.decoded = fullImagePairlisMovDecoded arguments := by cases arguments <;> rfl
  have prefixes : parsed.decoded.rawPrefixes = [] := by cases arguments <;> rfl
  have decodedLength : parsed.decoded.length = 2 := by cases arguments <;> rfl
  have grant : BusControl.grantDecision (fullImagePairlisMovData arguments before).bus before.inputs.hold = none := by
    simpa [fullImagePairlisMovData,ExecutionPhases.begin,ExecutionData.beginInstruction,ExecutionData.hasLock,
      fullImagePairlisMovConsumed,fullImageGcPairConsumed,BusControl.grantDecision] using quiet.noGrant
  have history := fullImageRam_read_epoch (before := fullImagePairlisMovData arguments before)
    (fullImagePairlisMovAddress arguments before.bus.machine.arch) rfl quiet.noReset quiet.owner quiet.idle grant rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents (fullImagePairlisMovBeats arguments before.bus.machine.arch))
      (fullImagePairlisMovBeats arguments before.bus.machine.arch) (fullImagePairlisMovRetired arguments profiles before) before.inputs := by
    rw [platform,quiet.world]
    simpa only [decoded,fullImagePairlisMovRetired] using InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs
      (fullImageGcReadEpochEvents (fullImagePairlisMovBeats arguments before.bus.machine.arch)) parsed quiet.idle quiet.acknowledge
      none (fullImagePairlisMovBeats arguments before.bus.machine.arch) (fullImagePairlisMovData arguments before) (fullImagePairlisMovArch arguments before.bus.machine.arch)
      (by rw [decoded];rfl) (by simpa [prefixes,fullImagePairlisMovData,fullImagePairlisMovBeats,ExecutionPhases.begin,
        ExecutionData.beginInstruction,fullImagePairlisMovConsumed,fullImageGcPairConsumed] using history)
      (by rw [decodedLength,decoded];exact fullImage_pairlis_mov_action arguments profiles before.bus.machine.arch)
  have operate : InputControl.CanOperate before := by refine ⟨quiet.noReset,quiet.previousReset,?_⟩;rw [quiet.running];decide
  have run : RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction parsed.events _ _ before.inputs)) (.ordinary (fullImagePairlisMovReturned arguments profiles before)) :=
    RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events _ _ (fullImagePairlisMovRetired arguments profiles before)
      before.inputs operate quiet.boundary quiet.running quiet.decision epoch)
  have same := (fullImage_pairlis_mov_returned_arch arguments profiles before).trans (fullImage_pairlis_mov_arch arguments before.bus.machine.arch)
  have core : SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImagePairlisMovReturned arguments profiles before).bus.machine.arch := by
    rw [same]
    have length : SectorLisp.X86.pairlisSiteLength (fullImagePairlisMovSite arguments) = 2 := by cases arguments <;> rfl
    simpa only [length] using fullCompile_pairlis_site_core (fullImagePairlisMovSite arguments) false compiled runtime cs
      (by cases arguments <;> exact quiet.entry)
  have fetch : parsed.events = fullImagePairlisMovFetchEvents arguments before.bus.machine := by cases arguments <;> rfl
  rw [fetch] at run
  exact ⟨run,core,same⟩

theorem fullImage_pairlis_mov_noGrant (arguments : Bool) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false) (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImagePairlisMovReturned arguments profiles before).bus
      (fullImagePairlisMovReturned arguments profiles before).inputs.hold = none := by
  simpa [BusControl.grantDecision,fullImagePairlisMovReturned,InputControl.afterInstruction,fullImagePairlisMovRetired,
    ExecutionPhases.retire,fullImagePairlisMovData,ExecutionPhases.begin,ExecutionData.beginInstruction,
    fullImagePairlisMovConsumed,fullImageGcPairConsumed,fullImagePairlisMovDecoded,Retirement.finishData,
    Retirement.needsQueueReset,unlocked] using noGrant

theorem fullImage_pairlis_mov_decision (arguments : Bool) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImagePairlisMovReturned arguments profiles before).bus.machine.arch.flags
      (fullImagePairlisMovReturned arguments profiles before).bus.machine.pending
      (fullImagePairlisMovReturned arguments profiles before).bus.machine.recognition
      (fullImagePairlisMovReturned arguments profiles before).inputs.intr = .executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImagePairlisMovReturned,InputControl.afterInstruction,fullImagePairlisMovRetired,ExecutionPhases.retire,
      fullImagePairlisMovData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImagePairlisMovConsumed,
      fullImageGcPairConsumed,fullImagePairlisMovDecoded,fullImagePairlisMovArch,ExecutionData.advance,
      SectorLisp.X86.setReg,SectorLisp.X86.setIp,Retirement.finishData,Retirement.needsQueueReset,
      Retirement.internalFor,Retirement.windowFor,Retirement.trapAt,InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

theorem fullImage_pairlis_mov_quiet (arguments : Bool) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (quiet : FullImagePairlisQueuedQuiet before before 0x8b (if arguments then 353 else 351) (fullImagePairlisMovCursor arguments)) :
    FullImagePairlisQueuedQuiet before (fullImagePairlisMovReturned arguments profiles before)
      (if arguments then 0xe8 else 0x8b) (if arguments then 355 else 353) (if arguments then 356 else 354) := by
  have ip : (fullImagePairlisMovReturned arguments profiles before).bus.machine.arch.ip = if arguments then 355 else 353 := by
    rw [fullImage_pairlis_mov_returned_arch]
    change before.bus.machine.arch.ip+2 = _
    rw [quiet.entry];cases arguments <;> rfl
  exact {
    world := rfl,inputs := rfl,queue := by cases arguments <;> change [BusAccess.highByte _] = [_] <;> decide,
    cursor := by cases arguments <;> rfl,entry := ip,owner := quiet.owner,running := rfl,
    noReset := quiet.noReset,previousReset := quiet.previousReset,boundary := quiet.boundary,idle := quiet.idle,
    acknowledge := quiet.acknowledge,unlocked := rfl,noNmi := quiet.noNmi,noIntr := quiet.noIntr,noTrap := quiet.noTrap,
    noGrant := fullImage_pairlis_mov_noGrant arguments profiles before quiet.unlocked quiet.noGrant,
    decision := fullImage_pairlis_mov_decision arguments profiles before quiet.noNmi quiet.noIntr quiet.noTrap }

end SlispCompiler.Correctness
