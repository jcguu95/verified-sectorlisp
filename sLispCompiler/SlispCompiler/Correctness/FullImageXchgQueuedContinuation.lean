import SlispCompiler.Correctness.FullImageGcCallerXchgEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

theorem fullImage_xchg_queued_returned_control (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImageGcCallerXchgReturned profiles before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageGcCallerXchgReturned profiles before).bus.machine.mode = .running ∧
    (fullImageGcCallerXchgReturned profiles before).previousReset = before.previousReset ∧
    (fullImageGcCallerXchgReturned profiles before).phase = before.phase ∧
    (fullImageGcCallerXchgReturned profiles before).bus.cycleActive = before.bus.cycleActive ∧
    (fullImageGcCallerXchgReturned profiles before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageGcCallerXchgReturned profiles before).bus.machine.locked = false ∧
    (fullImageGcCallerXchgReturned profiles before).bus.machine.pending.nmi = before.bus.machine.pending.nmi := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_xchg_queued_returned_decision (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false) (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageGcCallerXchgReturned profiles before).bus.machine.arch.flags
      (fullImageGcCallerXchgReturned profiles before).bus.machine.pending (fullImageGcCallerXchgReturned profiles before).bus.machine.recognition
      (fullImageGcCallerXchgReturned profiles before).inputs.intr = .executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImageGcCallerXchgReturned,InputControl.afterInstruction,fullImageGcCallerXchgRetired,ExecutionPhases.retire,fullImageGcCallerXchgData,
      ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageGcCallerXchgConsumed,Prefetch.consume,fullImageGcCallerXchgDecoded,
      Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,Retirement.trapAt,
      fullImageGcCallerXchgArch,SectorLisp.X86.execute,SectorLisp.X86.setIp,SectorLisp.X86.setReg,
      InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

theorem fullImage_xchg_queued_returned_noGrant (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false) (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageGcCallerXchgReturned profiles before).bus (fullImageGcCallerXchgReturned profiles before).inputs.hold = none := by
  simpa [BusControl.grantDecision,fullImageGcCallerXchgReturned,InputControl.afterInstruction,fullImageGcCallerXchgRetired,
    ExecutionPhases.retire,fullImageGcCallerXchgData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageGcCallerXchgConsumed,Prefetch.consume,
    fullImageGcCallerXchgDecoded,Retirement.finishData,Retirement.needsQueueReset,unlocked] using noGrant

end SlispCompiler.Correctness
