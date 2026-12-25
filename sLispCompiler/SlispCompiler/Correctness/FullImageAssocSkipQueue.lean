import SlispCompiler.Correctness.FullImageAssocSkipEvents
import SlispCompiler.Correctness.FullImageNativeEventReady

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

theorem fullImage_assoc_skip_noGrant (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageAssocSkipReturned profiles before).bus
      (fullImageAssocSkipReturned profiles before).inputs.hold = none := by
  simpa [BusControl.grantDecision,fullImageAssocSkipReturned,InputControl.afterInstruction,
    fullImageAssocSkipRetired,ExecutionPhases.retire,fullImageAssocSkipData,ExecutionPhases.begin,
    ExecutionData.beginInstruction,fullImageGcPairConsumed,fullImageAssocSkipDecoded,
    Retirement.finishData,Retirement.needsQueueReset,unlocked] using noGrant

theorem fullImage_assoc_skip_decision (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageAssocSkipReturned profiles before).bus.machine.arch.flags
      (fullImageAssocSkipReturned profiles before).bus.machine.pending
      (fullImageAssocSkipReturned profiles before).bus.machine.recognition
      (fullImageAssocSkipReturned profiles before).inputs.intr = .executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImageAssocSkipReturned,InputControl.afterInstruction,fullImageAssocSkipRetired,ExecutionPhases.retire,
      fullImageAssocSkipData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageGcPairConsumed,
      fullImageAssocSkipDecoded,fullImageAssocSkipArch,ExecutionData.advance,
      ArithmeticBus.flagged,Arithmetic.aluFlags,Arithmetic.carryFlags,SectorLisp.X86.setReg,SectorLisp.X86.setIp,
      Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,
      Retirement.trapAt,InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

/-- Real aligned refill retains the following original runtime opcode. -/
theorem fullCompile_assoc_skip_quiet {text : String} {image : Image} {before : InputControl.State Memory}
    (profiles : ExecutionData.Profiles) (compiled : Full.compile text=.ok image)
    (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (quiet : FullImagePairlisQueuedQuiet before before 0x3c 383 384) :
    FullImagePairlisQueuedQuiet before (fullImageAssocSkipReturned profiles before) 0x8b 385 386 := by
  have queue : (fullImageAssocSkipReturned profiles before).bus.machine.prefetch.bytes=[0x8b] := by
    change (fullImageGcPairConsumed before.bus.machine 384 0x8baf).prefetch.bytes=[0x8b]
    simp [fullImageGcPairConsumed] <;> decide
  have cursor : (fullImageAssocSkipReturned profiles before).bus.machine.prefetch.nextOffset=386 := by
    change (fullImageGcPairConsumed before.bus.machine 384 0x8baf).prefetch.nextOffset=386
    simp [fullImageGcPairConsumed]
  have ip : (fullImageAssocSkipReturned profiles before).bus.machine.arch.ip=385 := by
    rw [fullImage_assoc_skip_returned_arch]
    change before.bus.machine.arch.ip+2=_
    rw [quiet.entry];rfl
  exact ⟨rfl,rfl,queue,cursor,ip,quiet.owner,rfl,quiet.noReset,quiet.previousReset,quiet.boundary,quiet.idle,quiet.acknowledge,rfl,
    quiet.noNmi,quiet.noIntr,quiet.noTrap,fullImage_assoc_skip_noGrant profiles before quiet.unlocked quiet.noGrant,
    fullImage_assoc_skip_decision profiles before quiet.noNmi quiet.noIntr quiet.noTrap⟩

end SlispCompiler.Correctness
