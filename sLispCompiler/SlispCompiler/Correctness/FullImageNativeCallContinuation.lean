import SlispCompiler.Correctness.FullImageNativeCallBiosEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
/- Actual CALL retirement restores the callee's quiet event interface.
Aided by Muse Spark and Codex. -/
theorem fullImage_native_call_returned_decision (queued : Bool) (site : Nat) (displacement : Word) (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageNativeCallReturned queued profiles site displacement before).bus.machine.arch.flags
      (fullImageNativeCallReturned queued profiles site displacement before).bus.machine.pending
      (fullImageNativeCallReturned queued profiles site displacement before).bus.machine.recognition
      (fullImageNativeCallReturned queued profiles site displacement before).inputs.intr = .executeNext := by
  cases queued <;> by_cases even : site%2=0
  all_goals cases sampling : profiles.trapSampling <;>
    simp [fullImageNativeCallReturned,InputControl.afterInstruction,fullImageNativeCallRetired,
      ExecutionPhases.retire,fullImageNativeCallWritten,ExecutionPhases.refreshed,fullImageNativeCallData,
      ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageNativeCallConsumed,fullImageFreshTripleConsumed,fullImageFreshOddTripleConsumed,fullImageFreshTwoConsumed,fullImageFreshOddPairConsumed,fullImageGcPairConsumed,Prefetch.consume,even,
      fullImageNearCallDecoded,fullImageRamNearCallArch,Retirement.finishData,
      Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,Retirement.trapAt,
      Prefetch.reinitialize,SectorLisp.X86.execute,SectorLisp.X86.setReg,SectorLisp.X86.setIp,
      SectorLisp.X86.storeWord,SectorLisp.X86.setMemory,OperandBus.refresh,OperandBus.ramPlatform,
      InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

theorem fullImage_native_call_returned_noGrant (queued : Bool) (site : Nat) (displacement : Word) (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageNativeCallReturned queued profiles site displacement before).bus
      (fullImageNativeCallReturned queued profiles site displacement before).inputs.hold = none := by
  cases queued <;> by_cases even : site%2=0
  all_goals simpa [BusControl.grantDecision,fullImageNativeCallReturned,InputControl.afterInstruction,
    fullImageNativeCallRetired,ExecutionPhases.retire,fullImageNearCallDecoded,Retirement.finishData,
    Retirement.needsQueueReset,Prefetch.reinitialize,fullImageNativeCallWritten,ExecutionPhases.refreshed,
    fullImageNativeCallData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageNativeCallConsumed,fullImageFreshTripleConsumed,fullImageFreshOddTripleConsumed,fullImageFreshTwoConsumed,fullImageFreshOddPairConsumed,fullImageGcPairConsumed,Prefetch.consume,even,
    OperandBus.refresh,OperandBus.ramPlatform,unlocked] using noGrant

theorem fullImage_native_call_returned_control (queued : Bool) (site : Nat) (displacement : Word) (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) :
    (fullImageNativeCallReturned queued profiles site displacement before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageNativeCallReturned queued profiles site displacement before).bus.machine.mode = .running ∧
    (fullImageNativeCallReturned queued profiles site displacement before).previousReset = before.previousReset ∧
    (fullImageNativeCallReturned queued profiles site displacement before).phase = before.phase ∧
    (fullImageNativeCallReturned queued profiles site displacement before).bus.cycleActive = (fullImageNativeCallData queued site before).bus.cycleActive ∧
    (fullImageNativeCallReturned queued profiles site displacement before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageNativeCallReturned queued profiles site displacement before).bus.machine.locked = false ∧
    (fullImageNativeCallReturned queued profiles site displacement before).bus.machine.pending.nmi = before.bus.machine.pending.nmi := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageNativeCallReturned,fullImageNativeCallRetired,fullImageNativeCallWritten,fullImageNativeCallData,fullImageNativeCallConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩


/-- The real write/retirement endpoint is fresh and ready for the callee;
no selected continuation history is supplied. -/
theorem fullImage_native_call_returned_quiet (queued : Bool) (site : Nat) (displacement : Word)
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (ready : FullImageNativeEventReady before before) :
    FullImageGcRecursiveEventQuiet before (fullImageNativeCallReturned queued profiles site displacement before) := by
  let final := fullImageNativeCallReturned queued profiles site displacement before
  obtain ⟨arch,queue,cursor,world,inputs⟩ := fullImage_native_call_returned_frame queued profiles site displacement before
  obtain ⟨owner,running,reset,phase,idle,ack,unlocked,nmi⟩ := fullImage_native_call_returned_control queued site displacement profiles before
  have coherent : final.world=final.bus.machine.arch.memory := by rw [world,arch];rfl
  have flags : final.bus.machine.arch.flags=before.bus.machine.arch.flags := by rw [arch];rfl
  have cursorIp : final.bus.machine.prefetch.nextOffset=final.bus.machine.arch.ip := by rw [cursor,arch];rfl
  exact ⟨coherent,inputs,queue,cursorIp,owner.trans ready.owner,running,
    by rw [inputs];exact ready.noReset,reset.trans ready.previousReset,phase.trans ready.boundary,idle.trans ready.idle,
    ack.trans ready.acknowledge,unlocked,nmi.trans ready.noNmi,by rw [inputs];exact ready.noIntr,by rw [flags];exact ready.noTrap,
    fullImage_native_call_returned_noGrant queued site displacement profiles before ready.unlocked ready.noGrant,
    fullImage_native_call_returned_decision queued site displacement profiles before ready.noNmi ready.noIntr ready.noTrap⟩

end SlispCompiler.Correctness
