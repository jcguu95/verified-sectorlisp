import SlispCompiler.Correctness.FullImageRead20StosRuntime
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
/- Actual STOSB retirement control, aided by Muse Spark and Codex. -/
theorem fullImage_read20_stos_returned_control (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImageRead20StosReturned profiles before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageRead20StosReturned profiles before).bus.machine.mode = .running ∧
    (fullImageRead20StosReturned profiles before).previousReset = before.previousReset ∧
    (fullImageRead20StosReturned profiles before).phase = before.phase ∧
    (fullImageRead20StosReturned profiles before).bus.cycleActive = before.bus.cycleActive ∧
    (fullImageRead20StosReturned profiles before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageRead20StosReturned profiles before).bus.machine.locked = false ∧
    (fullImageRead20StosReturned profiles before).bus.machine.pending.nmi = before.bus.machine.pending.nmi := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_read20_stos_returned_decision (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false) (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageRead20StosReturned profiles before).bus.machine.arch.flags
      (fullImageRead20StosReturned profiles before).bus.machine.pending (fullImageRead20StosReturned profiles before).bus.machine.recognition
      (fullImageRead20StosReturned profiles before).inputs.intr = .executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImageRead20StosReturned,InputControl.afterInstruction,fullImageRead20StosRetired,ExecutionPhases.retire,fullImageRead20StosData,
      ExecutionPhases.begin,ExecutionPhases.refreshed,OperandBus.refresh,OperandBus.ramPlatform,ExecutionData.beginInstruction,fullImageRetFreshConsumed,fullImageRead20StosDecoded,
      Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,Retirement.trapAt,
      fullImageRead20StosArch,ExecutionData.advance,ControlFlow.nextIP,SectorLisp.X86.stosbData,SectorLisp.X86.stringDelta,SectorLisp.X86.setMemory,SectorLisp.X86.setIp,SectorLisp.X86.setReg,
      InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

theorem fullImage_read20_stos_returned_noGrant (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false) (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageRead20StosReturned profiles before).bus (fullImageRead20StosReturned profiles before).inputs.hold = none := by
  simpa [BusControl.grantDecision,fullImageRead20StosReturned,InputControl.afterInstruction,fullImageRead20StosRetired,
    ExecutionPhases.retire,fullImageRead20StosData,ExecutionPhases.begin,ExecutionPhases.refreshed,OperandBus.refresh,OperandBus.ramPlatform,ExecutionData.beginInstruction,fullImageRetFreshConsumed,
    fullImageRead20StosDecoded,Retirement.finishData,Retirement.needsQueueReset,unlocked] using noGrant

theorem fullImage_read20_stos_returned_ready (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (pre : FullImageNativeEventReady before before) :
    FullImageNativeEventReady before (fullImageRead20StosReturned profiles before) := by
  obtain ⟨_,memory,_,flags,world,inputs⟩ := fullImage_read20_stos_returned_frame profiles before
  obtain ⟨owner,running,reset,phase,idle,ack,unlocked,nmi⟩ := fullImage_read20_stos_returned_control profiles before
  exact ⟨world.trans memory.symm,inputs,owner.trans pre.owner,running,by rw [inputs];exact pre.noReset,
    reset.trans pre.previousReset,phase.trans pre.boundary,idle.trans pre.idle,ack.trans pre.acknowledge,
    unlocked,nmi.trans pre.noNmi,by rw [inputs];exact pre.noIntr,(congrArg (fun f => f.trap) flags).trans pre.noTrap,
    fullImage_read20_stos_returned_noGrant profiles before pre.unlocked pre.noGrant,
    fullImage_read20_stos_returned_decision profiles before pre.noNmi pre.noIntr pre.noTrap⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_read20_stos_returned_control
#print axioms SlispCompiler.Correctness.fullImage_read20_stos_returned_decision
#print axioms SlispCompiler.Correctness.fullImage_read20_stos_returned_noGrant
#print axioms SlispCompiler.Correctness.fullImage_read20_stos_returned_ready
