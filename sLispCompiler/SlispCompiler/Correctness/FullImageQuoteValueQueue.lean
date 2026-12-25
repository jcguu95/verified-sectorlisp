import SlispCompiler.Correctness.FullImageQuoteValueEvents
import SlispCompiler.Correctness.FullImageAssocValueResources
import SlispCompiler.Correctness.FullImageNativeEventReady

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

theorem fullImage_quote_value_noGrant (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageQuoteValueReturned profiles before).bus
      (fullImageQuoteValueReturned profiles before).inputs.hold = none := by
  simpa [BusControl.grantDecision,fullImageQuoteValueReturned,InputControl.afterInstruction,
    fullImageQuoteValueRetired,ExecutionPhases.retire,fullImageQuoteValueData,ExecutionPhases.begin,
    ExecutionData.beginInstruction,fullImageFreshOddPairConsumed,fullImageGcPairConsumed,fullImageAssocValueDecoded,fullImageEvCadrMovDecoded,fullImageEvCadrMovReg,fullImageEvCadrMovEA,
    Retirement.finishData,Retirement.needsQueueReset,unlocked] using noGrant

theorem fullImage_quote_value_decision (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageQuoteValueReturned profiles before).bus.machine.arch.flags
      (fullImageQuoteValueReturned profiles before).bus.machine.pending
      (fullImageQuoteValueReturned profiles before).bus.machine.recognition
      (fullImageQuoteValueReturned profiles before).inputs.intr = .executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImageQuoteValueReturned,InputControl.afterInstruction,fullImageQuoteValueRetired,ExecutionPhases.retire,
      fullImageQuoteValueData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageFreshOddPairConsumed,fullImageGcPairConsumed,
      fullImageAssocValueDecoded,fullImageEvCadrMovDecoded,fullImageEvCadrMovReg,fullImageEvCadrMovEA,fullImageAssocValueArch,ExecutionData.advance,
      fullImageEvCadrMovArch,SectorLisp.X86.setReg,SectorLisp.X86.setIp,
      Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,
      Retirement.trapAt,InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

/-- Real aligned refill retains the following original runtime opcode. -/
theorem fullCompile_quote_value_quiet {text : String} {image : Image} {before : InputControl.State Memory}
    (profiles : ExecutionData.Profiles) (compiled : Full.compile text=.ok image)
    (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip=385) (quiet : FullImageGcRecursiveEventQuiet before before) :
    FullImagePairlisQueuedQuiet before (fullImageQuoteValueReturned profiles before) 0xc3 387 388 := by
  obtain ⟨opcode,word⟩ := fullCompile_quote_value_bytes compiled runtime cs
  have queue : (fullImageQuoteValueReturned profiles before).bus.machine.prefetch.bytes=[0xc3] := by
    change (fullImageFreshOddPairConsumed before.bus.machine 385).prefetch.bytes=[0xc3]
    simp only [fullImageFreshOddPairConsumed,show (385 : Word)+1=386 by decide,word]
    simp [fullImageFreshOddPairConsumed,fullImageGcPairConsumed] <;> decide
  have cursor : (fullImageQuoteValueReturned profiles before).bus.machine.prefetch.nextOffset=388 := by
    change (fullImageFreshOddPairConsumed before.bus.machine 385).prefetch.nextOffset=388
    simp [fullImageFreshOddPairConsumed,fullImageGcPairConsumed]
  have ip : (fullImageQuoteValueReturned profiles before).bus.machine.arch.ip=387 := by
    rw [fullImage_quote_value_returned_arch]
    change before.bus.machine.arch.ip+2=_
    rw [entry];rfl
  exact ⟨rfl,rfl,queue,cursor,ip,quiet.owner,rfl,quiet.noReset,quiet.previousReset,quiet.boundary,quiet.idle,quiet.acknowledge,rfl,
    quiet.noNmi,quiet.noIntr,quiet.noTrap,fullImage_quote_value_noGrant profiles before quiet.unlocked quiet.noGrant,
    fullImage_quote_value_decision profiles before quiet.noNmi quiet.noIntr quiet.noTrap⟩

end SlispCompiler.Correctness
