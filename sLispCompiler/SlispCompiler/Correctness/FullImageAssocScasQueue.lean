import SlispCompiler.Correctness.FullImageAssocScasResources
import SlispCompiler.Correctness.FullImageNativeEventReady

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

theorem fullImage_assoc_scas_noGrant (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageAssocScasReturned profiles before).bus
      (fullImageAssocScasReturned profiles before).inputs.hold = none := by
  simpa [BusControl.grantDecision,fullImageAssocScasReturned,InputControl.afterInstruction,
    fullImageAssocScasRetired,ExecutionPhases.retire,fullImageAssocScasData,ExecutionPhases.begin,
    ExecutionData.beginInstruction,fullImageRetFreshConsumed,fullImageAssocScasDecoded,
    Retirement.finishData,Retirement.needsQueueReset,unlocked] using noGrant

theorem fullImage_assoc_scas_decision (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageAssocScasReturned profiles before).bus.machine.arch.flags
      (fullImageAssocScasReturned profiles before).bus.machine.pending
      (fullImageAssocScasReturned profiles before).bus.machine.recognition
      (fullImageAssocScasReturned profiles before).inputs.intr = .executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImageAssocScasReturned,InputControl.afterInstruction,fullImageAssocScasRetired,ExecutionPhases.retire,
      fullImageAssocScasData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageRetFreshConsumed,
      fullImageAssocScasDecoded,fullImageAssocScasArch,ExecutionData.advance,
      StringData.finishIteration,StringData.updateIndices,readAccumulator,Arithmetic.carryFlags,SectorLisp.X86.setReg,SectorLisp.X86.setIp,
      Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,
      Retirement.trapAt,InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

/-- The actual AF/75 aligned refill retains the real queued JNE at381. -/
theorem fullCompile_assoc_scas_quiet {text : String} {image : Image} {before : InputControl.State Memory}
    (profiles : ExecutionData.Profiles) (compiled : Full.compile text=.ok image)
    (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip=380) (quiet : FullImageGcRecursiveEventQuiet before before) :
    FullImagePairlisQueuedQuiet before (fullImageAssocScasReturned profiles before) 0x75 381 382 := by
  have next : before.bus.machine.prefetch.nextOffset=380 := quiet.cursor.trans entry
  have word := (fullCompile_assoc_scas_word compiled runtime cs next).2
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  have queue : (fullImageAssocScasReturned profiles before).bus.machine.prefetch.bytes=[0x75] := by
    change (fullImageRetFreshConsumed before.bus.machine).prefetch.bytes=[0x75]
    simp [fullImageRetFreshConsumed,PrefetchBus.target,BusAccess.Target.aligned,SectorLisp.X86.physical,fixed,next,word] <;> decide
  have cursor : (fullImageAssocScasReturned profiles before).bus.machine.prefetch.nextOffset=382 := by
    change (fullImageRetFreshConsumed before.bus.machine).prefetch.nextOffset=382
    simp [fullImageRetFreshConsumed,PrefetchBus.target,BusAccess.Target.aligned,SectorLisp.X86.physical,fixed,next]
  have ip : (fullImageAssocScasReturned profiles before).bus.machine.arch.ip=381 := by
    rw [fullImage_assoc_scas_returned_arch]
    change before.bus.machine.arch.ip+1=_
    rw [entry];rfl
  exact ⟨rfl,rfl,queue,cursor,ip,quiet.owner,rfl,quiet.noReset,quiet.previousReset,quiet.boundary,quiet.idle,quiet.acknowledge,rfl,
    quiet.noNmi,quiet.noIntr,quiet.noTrap,fullImage_assoc_scas_noGrant profiles before quiet.unlocked quiet.noGrant,
    fullImage_assoc_scas_decision profiles before quiet.noNmi quiet.noIntr quiet.noTrap⟩

end SlispCompiler.Correctness
