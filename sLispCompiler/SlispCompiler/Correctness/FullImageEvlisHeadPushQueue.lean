import SlispCompiler.Correctness.FullImageEvlisHeadPushEvents
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
theorem fullImage_evlis_head_push_returned_decision (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false) (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageEvlisHeadPushReturned profiles before).bus.machine.arch.flags
      (fullImageEvlisHeadPushReturned profiles before).bus.machine.pending (fullImageEvlisHeadPushReturned profiles before).bus.machine.recognition
      (fullImageEvlisHeadPushReturned profiles before).inputs.intr = .executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImageEvlisHeadPushReturned,InputControl.afterInstruction,fullImageEvlisHeadPushRetired,ExecutionPhases.retire,fullImageEvlisHeadPushWritten,ExecutionPhases.refreshed,fullImageGcFreshPushWorld,OperandBus.refresh,OperandBus.ramPlatform,fullImageEvlisHeadPushData,
      ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageGcPairConsumed,fullImageEvlisHeadPushDecoded,
      Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,Retirement.trapAt,
      fullImageGcFreshPushWorld,gcFresh308After,gcFresh308Instruction,
      SectorLisp.X86.RuntimeCore.execute,SectorLisp.X86.LogicCore.execute,SectorLisp.X86.FullCore.execute,
      SectorLisp.X86.execute,SectorLisp.X86.setIp,SectorLisp.X86.setReg,SectorLisp.X86.storeWord,SectorLisp.X86.setMemory,SectorLisp.X86.writeOperand,
      InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

theorem fullImage_evlis_head_push_returned_noGrant (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false) (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageEvlisHeadPushReturned profiles before).bus (fullImageEvlisHeadPushReturned profiles before).inputs.hold = none := by
  simpa [BusControl.grantDecision,fullImageEvlisHeadPushReturned,InputControl.afterInstruction,fullImageEvlisHeadPushRetired,
    ExecutionPhases.retire,fullImageEvlisHeadPushWritten,ExecutionPhases.refreshed,fullImageGcFreshPushWorld,OperandBus.refresh,OperandBus.ramPlatform,fullImageEvlisHeadPushData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageGcPairConsumed,
    fullImageEvlisHeadPushDecoded,Retirement.finishData,Retirement.needsQueueReset,unlocked] using noGrant

/-- Actual queued FF/31 PUSH retains queued8B and the aligned230 cursor. -/
theorem fullImage_evlis_head_push_quiet (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (quiet : FullImagePairlisQueuedQuiet before before 0xff 227 228) :
    FullImagePairlisQueuedQuiet before (fullImageEvlisHeadPushReturned profiles before) 0x8b 229 230 := by
  have ip : (fullImageEvlisHeadPushReturned profiles before).bus.machine.arch.ip=229 := by
    change before.bus.machine.arch.ip+2=229;rw [quiet.entry];rfl
  exact ⟨rfl,rfl,rfl,rfl,ip,quiet.owner,rfl,quiet.noReset,quiet.previousReset,quiet.boundary,quiet.idle,quiet.acknowledge,rfl,
    quiet.noNmi,quiet.noIntr,quiet.noTrap,fullImage_evlis_head_push_returned_noGrant profiles before quiet.unlocked quiet.noGrant,
    fullImage_evlis_head_push_returned_decision profiles before quiet.noNmi quiet.noIntr quiet.noTrap⟩
end SlispCompiler.Correctness
