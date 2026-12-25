import SlispCompiler.Correctness.FullImageEvconMovResources
import SlispCompiler.Correctness.FullImageNativeEventReady

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

theorem fullImage_evcon_mov_noGrant (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageEvconMovReturned profiles before).bus
      (fullImageEvconMovReturned profiles before).inputs.hold = none := by
  simpa [BusControl.grantDecision,fullImageEvconMovReturned,InputControl.afterInstruction,
    fullImageEvconMovRetired,ExecutionPhases.retire,fullImageEvconMovData,ExecutionPhases.begin,
    ExecutionData.beginInstruction,fullImageGcPairConsumed,fullImageEvconMovDecoded,fullImageEvconMovDecoded,fullImageEvconMovReg,fullImageEvconMovEA,
    Retirement.finishData,Retirement.needsQueueReset,unlocked] using noGrant

theorem fullImage_evcon_mov_decision (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageEvconMovReturned profiles before).bus.machine.arch.flags
      (fullImageEvconMovReturned profiles before).bus.machine.pending
      (fullImageEvconMovReturned profiles before).bus.machine.recognition
      (fullImageEvconMovReturned profiles before).inputs.intr = .executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImageEvconMovReturned,InputControl.afterInstruction,fullImageEvconMovRetired,ExecutionPhases.retire,
      fullImageEvconMovData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageGcPairConsumed,
      fullImageEvconMovDecoded,fullImageEvconMovDecoded,fullImageEvconMovReg,fullImageEvconMovEA,fullImageEvconMovArch,ExecutionData.advance,
      fullImageEvconMovArch,SectorLisp.X86.setReg,SectorLisp.X86.setIp,
      Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,
      Retirement.trapAt,InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

/-- Real aligned refill retains the following original runtime opcode. -/
theorem fullCompile_evcon_mov_quiet {text : String} {image : Image} {before : InputControl.State Memory}
    (profiles : ExecutionData.Profiles) (compiled : Full.compile text=.ok image)
    (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (quiet : FullImagePairlisQueuedQuiet before before 0x8b 391 392) :
    FullImagePairlisQueuedQuiet before (fullImageEvconMovReturned profiles before) 0xad 393 394 := by
  have queue : (fullImageEvconMovReturned profiles before).bus.machine.prefetch.bytes=[0xad] := by
    change (fullImageGcPairConsumed before.bus.machine 392 0xad35).prefetch.bytes=[0xad]
    simp [fullImageGcPairConsumed] <;> decide
  have cursor : (fullImageEvconMovReturned profiles before).bus.machine.prefetch.nextOffset=394 := by
    change (fullImageGcPairConsumed before.bus.machine 392 0xad35).prefetch.nextOffset=394
    simp [fullImageGcPairConsumed]
  have ip : (fullImageEvconMovReturned profiles before).bus.machine.arch.ip=393 := by
    rw [fullImage_evcon_mov_returned_arch]
    change before.bus.machine.arch.ip+2=_
    rw [quiet.entry];rfl
  exact ⟨rfl,rfl,queue,cursor,ip,quiet.owner,rfl,quiet.noReset,quiet.previousReset,quiet.boundary,quiet.idle,quiet.acknowledge,rfl,
    quiet.noNmi,quiet.noIntr,quiet.noTrap,fullImage_evcon_mov_noGrant profiles before quiet.unlocked quiet.noGrant,
    fullImage_evcon_mov_decision profiles before quiet.noNmi quiet.noIntr quiet.noTrap⟩

end SlispCompiler.Correctness
