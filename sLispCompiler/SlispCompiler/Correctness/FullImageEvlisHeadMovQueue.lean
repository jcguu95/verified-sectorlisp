import SlispCompiler.Correctness.FullImageEvlisHeadMovResources
import SlispCompiler.Correctness.FullImageNativeEventReady

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

theorem fullImage_evlis_head_mov_noGrant (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageEvlisHeadMovReturned profiles before).bus
      (fullImageEvlisHeadMovReturned profiles before).inputs.hold = none := by
  simpa [BusControl.grantDecision,fullImageEvlisHeadMovReturned,InputControl.afterInstruction,
    fullImageEvlisHeadMovRetired,ExecutionPhases.retire,fullImageEvlisHeadMovData,ExecutionPhases.begin,
    ExecutionData.beginInstruction,fullImageGcPairConsumed,fullImageEvlisHeadMovDecoded,fullImageEvlisHeadMovDecoded,fullImageEvlisHeadMovReg,fullImageEvlisHeadMovEA,
    Retirement.finishData,Retirement.needsQueueReset,unlocked] using noGrant

theorem fullImage_evlis_head_mov_decision (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageEvlisHeadMovReturned profiles before).bus.machine.arch.flags
      (fullImageEvlisHeadMovReturned profiles before).bus.machine.pending
      (fullImageEvlisHeadMovReturned profiles before).bus.machine.recognition
      (fullImageEvlisHeadMovReturned profiles before).inputs.intr = .executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImageEvlisHeadMovReturned,InputControl.afterInstruction,fullImageEvlisHeadMovRetired,ExecutionPhases.retire,
      fullImageEvlisHeadMovData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageGcPairConsumed,
      fullImageEvlisHeadMovDecoded,fullImageEvlisHeadMovDecoded,fullImageEvlisHeadMovReg,fullImageEvlisHeadMovEA,fullImageEvlisHeadMovArch,ExecutionData.advance,
      fullImageEvlisHeadMovArch,SectorLisp.X86.setReg,SectorLisp.X86.setIp,
      Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,
      Retirement.trapAt,InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

/-- Real aligned refill retains the following original runtime opcode. -/
theorem fullCompile_evlis_head_mov_quiet {text : String} {image : Image} {before : InputControl.State Memory}
    (profiles : ExecutionData.Profiles) (compiled : Full.compile text=.ok image)
    (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (quiet : FullImagePairlisQueuedQuiet before before 0x8b 229 230) :
    FullImagePairlisQueuedQuiet before (fullImageEvlisHeadMovReturned profiles before) 0xe8 231 232 := by
  have queue : (fullImageEvlisHeadMovReturned profiles before).bus.machine.prefetch.bytes=[0xe8] := by
    change (fullImageGcPairConsumed before.bus.machine 230 0xe805).prefetch.bytes=[0xe8]
    simp [fullImageGcPairConsumed] <;> decide
  have cursor : (fullImageEvlisHeadMovReturned profiles before).bus.machine.prefetch.nextOffset=232 := by
    change (fullImageGcPairConsumed before.bus.machine 230 0xe805).prefetch.nextOffset=232
    simp [fullImageGcPairConsumed]
  have ip : (fullImageEvlisHeadMovReturned profiles before).bus.machine.arch.ip=231 := by
    rw [fullImage_evlis_head_mov_returned_arch]
    change before.bus.machine.arch.ip+2=_
    rw [quiet.entry];rfl
  exact ⟨rfl,rfl,queue,cursor,ip,quiet.owner,rfl,quiet.noReset,quiet.previousReset,quiet.boundary,quiet.idle,quiet.acknowledge,rfl,
    quiet.noNmi,quiet.noIntr,quiet.noTrap,fullImage_evlis_head_mov_noGrant profiles before quiet.unlocked quiet.noGrant,
    fullImage_evlis_head_mov_decision profiles before quiet.noNmi quiet.noIntr quiet.noTrap⟩

end SlispCompiler.Correctness
