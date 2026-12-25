import SlispCompiler.Correctness.FullImagePairlisEnvXchgEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

theorem fullImage_pairlis_env_xchg_queued_returned_control (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImagePairlisEnvXchgReturned profiles before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImagePairlisEnvXchgReturned profiles before).bus.machine.mode = .running ∧
    (fullImagePairlisEnvXchgReturned profiles before).previousReset = before.previousReset ∧
    (fullImagePairlisEnvXchgReturned profiles before).phase = before.phase ∧
    (fullImagePairlisEnvXchgReturned profiles before).bus.cycleActive = before.bus.cycleActive ∧
    (fullImagePairlisEnvXchgReturned profiles before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImagePairlisEnvXchgReturned profiles before).bus.machine.locked = false ∧
    (fullImagePairlisEnvXchgReturned profiles before).bus.machine.pending.nmi = before.bus.machine.pending.nmi := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_pairlis_env_xchg_queued_returned_decision (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false) (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImagePairlisEnvXchgReturned profiles before).bus.machine.arch.flags
      (fullImagePairlisEnvXchgReturned profiles before).bus.machine.pending (fullImagePairlisEnvXchgReturned profiles before).bus.machine.recognition
      (fullImagePairlisEnvXchgReturned profiles before).inputs.intr = .executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImagePairlisEnvXchgReturned,InputControl.afterInstruction,fullImagePairlisEnvXchgRetired,ExecutionPhases.retire,fullImagePairlisEnvXchgData,
      ExecutionPhases.begin,ExecutionData.beginInstruction,fullImagePairlisEnvXchgConsumed,Prefetch.consume,fullImagePairlisEnvXchgDecoded,
      Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,Retirement.trapAt,
      fullImagePairlisEnvXchgArch,SectorLisp.X86.execute,SectorLisp.X86.setIp,SectorLisp.X86.setReg,
      InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

theorem fullImage_pairlis_env_xchg_queued_returned_noGrant (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false) (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImagePairlisEnvXchgReturned profiles before).bus (fullImagePairlisEnvXchgReturned profiles before).inputs.hold = none := by
  simpa [BusControl.grantDecision,fullImagePairlisEnvXchgReturned,InputControl.afterInstruction,fullImagePairlisEnvXchgRetired,
    ExecutionPhases.retire,fullImagePairlisEnvXchgData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImagePairlisEnvXchgConsumed,Prefetch.consume,
    fullImagePairlisEnvXchgDecoded,Retirement.finishData,Retirement.needsQueueReset,unlocked] using noGrant

end SlispCompiler.Correctness
