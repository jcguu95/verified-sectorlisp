import SlispCompiler.Correctness.FullImageAssocValueResources
import SlispCompiler.Correctness.FullImageNativeEventReady

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

theorem fullImage_assoc_value_noGrant (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageAssocValueReturned profiles before).bus
      (fullImageAssocValueReturned profiles before).inputs.hold = none := by
  simpa [BusControl.grantDecision,fullImageAssocValueReturned,InputControl.afterInstruction,
    fullImageAssocValueRetired,ExecutionPhases.retire,fullImageAssocValueData,ExecutionPhases.begin,
    ExecutionData.beginInstruction,fullImageGcPairConsumed,fullImageAssocValueDecoded,fullImageEvCadrMovDecoded,fullImageEvCadrMovReg,fullImageEvCadrMovEA,
    Retirement.finishData,Retirement.needsQueueReset,unlocked] using noGrant

theorem fullImage_assoc_value_decision (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageAssocValueReturned profiles before).bus.machine.arch.flags
      (fullImageAssocValueReturned profiles before).bus.machine.pending
      (fullImageAssocValueReturned profiles before).bus.machine.recognition
      (fullImageAssocValueReturned profiles before).inputs.intr = .executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImageAssocValueReturned,InputControl.afterInstruction,fullImageAssocValueRetired,ExecutionPhases.retire,
      fullImageAssocValueData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageGcPairConsumed,
      fullImageAssocValueDecoded,fullImageEvCadrMovDecoded,fullImageEvCadrMovReg,fullImageEvCadrMovEA,fullImageAssocValueArch,ExecutionData.advance,
      fullImageEvCadrMovArch,SectorLisp.X86.setReg,SectorLisp.X86.setIp,
      Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,
      Retirement.trapAt,InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

/-- Real aligned refill retains the following original runtime opcode. -/
theorem fullCompile_assoc_value_quiet {text : String} {image : Image} {before : InputControl.State Memory}
    (profiles : ExecutionData.Profiles) (compiled : Full.compile text=.ok image)
    (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (quiet : FullImagePairlisQueuedQuiet before before 0x8b 385 386) :
    FullImagePairlisQueuedQuiet before (fullImageAssocValueReturned profiles before) 0xc3 387 388 := by
  have queue : (fullImageAssocValueReturned profiles before).bus.machine.prefetch.bytes=[0xc3] := by
    change (fullImageGcPairConsumed before.bus.machine 386 0xc305).prefetch.bytes=[0xc3]
    simp [fullImageGcPairConsumed] <;> decide
  have cursor : (fullImageAssocValueReturned profiles before).bus.machine.prefetch.nextOffset=388 := by
    change (fullImageGcPairConsumed before.bus.machine 386 0xc305).prefetch.nextOffset=388
    simp [fullImageGcPairConsumed]
  have ip : (fullImageAssocValueReturned profiles before).bus.machine.arch.ip=387 := by
    rw [fullImage_assoc_value_returned_arch]
    change before.bus.machine.arch.ip+2=_
    rw [quiet.entry];rfl
  exact ⟨rfl,rfl,queue,cursor,ip,quiet.owner,rfl,quiet.noReset,quiet.previousReset,quiet.boundary,quiet.idle,quiet.acknowledge,rfl,
    quiet.noNmi,quiet.noIntr,quiet.noTrap,fullImage_assoc_value_noGrant profiles before quiet.unlocked quiet.noGrant,
    fullImage_assoc_value_decision profiles before quiet.noNmi quiet.noIntr quiet.noTrap⟩

end SlispCompiler.Correctness
