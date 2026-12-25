import SlispCompiler.Correctness.FullImageEvCadrMovParse
import SlispCompiler.Correctness.FullImagePairlisPushResources

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageEvCadrMovData (body : Bool) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin {before.bus with machine := fullImageEvCadrMovConsumed body before.bus.machine} before.bus.machine.arch.memory []
def fullImageEvCadrMovRetired (body : Bool) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles (fullImageEvCadrMovDecoded body).instruction before.bus.machine
    (fullImageEvCadrMovData body before) (fullImageEvCadrMovArch body before.bus.machine.arch)
def fullImageEvCadrMovReturned (body : Bool) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageEvCadrMovRetired body profiles before) before.inputs

theorem fullImage_evcadr_mov_returned_arch (body : Bool) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImageEvCadrMovReturned body profiles before).bus.machine.arch = fullImageEvCadrMovArch body before.bus.machine.arch := by
  exact Retirement.finish_keeps_actual_arch (fullImageEvCadrMovDecoded body).instruction before.bus.machine
    {(fullImageEvCadrMovData body before).bus.machine with arch := fullImageEvCadrMovArch body before.bus.machine.arch} .completed profiles.trapSampling

/-- Genuine queued8B, aligned ModRM/patched-next-opcode refill and original-address
RAM read construct either MOV405 or MOV407 on the SAME event/Core state. -/
theorem fullCompile_evcadr_mov_events {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (body : Bool) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (platform : environment.platform = OperandBus.ramPlatform)
    (quiet : FullImagePairlisQueuedQuiet before before 0x8b (if body then 407 else 405) (fullImageEvCadrMovCursor body)) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageEvCadrMovFetchEvents body before.bus.machine)
        (fullImageGcReadEpochEvents (fullImageEvCadrMovBeats body before.bus.machine.arch))
        (fullImageEvCadrMovBeats body before.bus.machine.arch) before.inputs))
      (.ordinary (fullImageEvCadrMovReturned body profiles before)) ∧
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageEvCadrMovReturned body profiles before).bus.machine.arch ∧
    (fullImageEvCadrMovReturned body profiles before).bus.machine.arch = SectorLisp.X86.FullCore.execute
      (SectorLisp.X86.evCadrSiteInstruction (fullImageEvCadrMovSite body)) 2 before.bus.machine.arch := by
  let parsed := fullCompile_evcadr_mov_parsed body compiled runtime cs quiet.queue quiet.cursor quiet.owner
  have decoded : parsed.decoded = fullImageEvCadrMovDecoded body := by cases body <;> rfl
  have prefixes : parsed.decoded.rawPrefixes = [] := by cases body <;> rfl
  have decodedLength : parsed.decoded.length = 2 := by cases body <;> rfl
  have grant : BusControl.grantDecision (fullImageEvCadrMovData body before).bus before.inputs.hold = none := by
    simpa [fullImageEvCadrMovData,ExecutionPhases.begin,ExecutionData.beginInstruction,ExecutionData.hasLock,
      fullImageEvCadrMovConsumed,fullImageGcPairConsumed,BusControl.grantDecision] using quiet.noGrant
  have history := fullImageRam_read_epoch (before := fullImageEvCadrMovData body before)
    (fullImageEvCadrMovAddress body before.bus.machine.arch) rfl quiet.noReset quiet.owner quiet.idle grant rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents (fullImageEvCadrMovBeats body before.bus.machine.arch))
      (fullImageEvCadrMovBeats body before.bus.machine.arch) (fullImageEvCadrMovRetired body profiles before) before.inputs := by
    rw [platform,quiet.world]
    simpa only [decoded,fullImageEvCadrMovRetired] using InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs
      (fullImageGcReadEpochEvents (fullImageEvCadrMovBeats body before.bus.machine.arch)) parsed quiet.idle quiet.acknowledge
      none (fullImageEvCadrMovBeats body before.bus.machine.arch) (fullImageEvCadrMovData body before) (fullImageEvCadrMovArch body before.bus.machine.arch)
      (by rw [decoded];rfl) (by simpa [prefixes,fullImageEvCadrMovData,fullImageEvCadrMovBeats,ExecutionPhases.begin,
        ExecutionData.beginInstruction,fullImageEvCadrMovConsumed,fullImageGcPairConsumed] using history)
      (by rw [decodedLength,decoded];exact fullImage_evcadr_mov_action body profiles before.bus.machine.arch)
  have operate : InputControl.CanOperate before := by refine ⟨quiet.noReset,quiet.previousReset,?_⟩;rw [quiet.running];decide
  have run : RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction parsed.events _ _ before.inputs)) (.ordinary (fullImageEvCadrMovReturned body profiles before)) :=
    RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events _ _ (fullImageEvCadrMovRetired body profiles before)
      before.inputs operate quiet.boundary quiet.running quiet.decision epoch)
  have same := (fullImage_evcadr_mov_returned_arch body profiles before).trans (fullImage_evcadr_mov_arch body before.bus.machine.arch)
  have core : SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageEvCadrMovReturned body profiles before).bus.machine.arch := by
    rw [same]
    have length : SectorLisp.X86.evCadrSiteLength (fullImageEvCadrMovSite body) = 2 := by cases body <;> rfl
    simpa only [length] using fullCompile_evcadr_site_core (fullImageEvCadrMovSite body) compiled runtime cs
      (by cases body <;> exact quiet.entry)
  have fetch : parsed.events = fullImageEvCadrMovFetchEvents body before.bus.machine := by cases body <;> rfl
  rw [fetch] at run
  exact ⟨run,core,same⟩

theorem fullImage_evcadr_mov_noGrant (body : Bool) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false) (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageEvCadrMovReturned body profiles before).bus
      (fullImageEvCadrMovReturned body profiles before).inputs.hold = none := by
  simpa [BusControl.grantDecision,fullImageEvCadrMovReturned,InputControl.afterInstruction,fullImageEvCadrMovRetired,
    ExecutionPhases.retire,fullImageEvCadrMovData,ExecutionPhases.begin,ExecutionData.beginInstruction,
    fullImageEvCadrMovConsumed,fullImageGcPairConsumed,fullImageEvCadrMovDecoded,Retirement.finishData,
    Retirement.needsQueueReset,unlocked] using noGrant

theorem fullImage_evcadr_mov_decision (body : Bool) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageEvCadrMovReturned body profiles before).bus.machine.arch.flags
      (fullImageEvCadrMovReturned body profiles before).bus.machine.pending
      (fullImageEvCadrMovReturned body profiles before).bus.machine.recognition
      (fullImageEvCadrMovReturned body profiles before).inputs.intr = .executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImageEvCadrMovReturned,InputControl.afterInstruction,fullImageEvCadrMovRetired,ExecutionPhases.retire,
      fullImageEvCadrMovData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageEvCadrMovConsumed,
      fullImageGcPairConsumed,fullImageEvCadrMovDecoded,fullImageEvCadrMovArch,ExecutionData.advance,
      SectorLisp.X86.setReg,SectorLisp.X86.setIp,Retirement.finishData,Retirement.needsQueueReset,
      Retirement.internalFor,Retirement.windowFor,Retirement.trapAt,InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

theorem fullImage_evcadr_mov_quiet (body : Bool) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (quiet : FullImagePairlisQueuedQuiet before before 0x8b (if body then 407 else 405) (fullImageEvCadrMovCursor body)) :
    FullImagePairlisQueuedQuiet before (fullImageEvCadrMovReturned body profiles before)
      (if body then 0xe9 else 0x8b) (if body then 409 else 407) (if body then 410 else 408) := by
  have ip : (fullImageEvCadrMovReturned body profiles before).bus.machine.arch.ip = if body then 409 else 407 := by
    rw [fullImage_evcadr_mov_returned_arch]
    change before.bus.machine.arch.ip+2 = _
    rw [quiet.entry];cases body <;> rfl
  exact {
    world := rfl,inputs := rfl,queue := by cases body <;> change [BusAccess.highByte _] = [_] <;> decide,
    cursor := by cases body <;> rfl,entry := ip,owner := quiet.owner,running := rfl,
    noReset := quiet.noReset,previousReset := quiet.previousReset,boundary := quiet.boundary,idle := quiet.idle,
    acknowledge := quiet.acknowledge,unlocked := rfl,noNmi := quiet.noNmi,noIntr := quiet.noIntr,noTrap := quiet.noTrap,
    noGrant := fullImage_evcadr_mov_noGrant body profiles before quiet.unlocked quiet.noGrant,
    decision := fullImage_evcadr_mov_decision body profiles before quiet.noNmi quiet.noIntr quiet.noTrap }

end SlispCompiler.Correctness
