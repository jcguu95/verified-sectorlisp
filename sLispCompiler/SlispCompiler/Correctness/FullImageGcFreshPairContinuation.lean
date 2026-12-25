import SlispCompiler.Correctness.FullImageGcFreshPairEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

theorem fullImageGc_fresh_pair_returned_arch (kind : FullImageGcFreshPairKind)
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImageGcFreshPairReturned kind profiles before).bus.machine.arch =
      kind.arch before.bus.machine.arch := by cases kind <;> rfl

theorem fullCompile_gc_fresh_pair_returned_core {text : String} {image : Image}
    (kind : FullImageGcFreshPairKind) (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = BitVec.ofNat 16 kind.offset) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch
      (fullImageGcFreshPairReturned kind profiles before).bus.machine.arch := by
  rw [fullImageGc_fresh_pair_returned_arch]
  have window := fullCompile_gcFresh_originalWindow compiled runtime
  cases kind with
  | push =>
      exact runtimeOriginalWindow_gcFresh_step_308
        (window.subwindow (skip := 0) (kept := 6) (by decide)) cs entry
  | mov => exact runtimeOriginalWindow_gcFresh_step_310 window cs entry

theorem fullImageGc_fresh_pair_returned_control (kind : FullImageGcFreshPairKind) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImageGcFreshPairReturned kind profiles before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageGcFreshPairReturned kind profiles before).bus.machine.mode = .running ∧
    (fullImageGcFreshPairReturned kind profiles before).previousReset = before.previousReset ∧
    (fullImageGcFreshPairReturned kind profiles before).phase = before.phase ∧
    (fullImageGcFreshPairReturned kind profiles before).bus.cycleActive = before.bus.cycleActive ∧
    (fullImageGcFreshPairReturned kind profiles before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageGcFreshPairReturned kind profiles before).bus.machine.locked = false ∧
    (fullImageGcFreshPairReturned kind profiles before).bus.machine.pending.nmi = before.bus.machine.pending.nmi := by cases kind <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImageGc_fresh_pair_returned_decision (kind : FullImageGcFreshPairKind) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false) (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageGcFreshPairReturned kind profiles before).bus.machine.arch.flags
      (fullImageGcFreshPairReturned kind profiles before).bus.machine.pending (fullImageGcFreshPairReturned kind profiles before).bus.machine.recognition
      (fullImageGcFreshPairReturned kind profiles before).inputs.intr = .executeNext := by
  cases kind <;> cases sampling : profiles.trapSampling <;>
    simp [fullImageGcFreshPairReturned,InputControl.afterInstruction,fullImageGcFreshPairRetired,ExecutionPhases.retire,fullImageGcFreshPairWritten,ExecutionPhases.refreshed,FullImageGcFreshPairKind.world,OperandBus.refresh,OperandBus.ramPlatform,fullImageGcFreshPairData,
      ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageFreshTwoConsumed,FullImageGcFreshPairKind.instruction,
      Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,Retirement.trapAt,
      FullImageGcFreshPairKind.arch,gcFresh308After,gcFresh310After,gcFresh308Instruction,gcFresh310Instruction,
      SectorLisp.X86.RuntimeCore.execute,SectorLisp.X86.LogicCore.execute,SectorLisp.X86.FullCore.execute,
      SectorLisp.X86.execute,SectorLisp.X86.setIp,SectorLisp.X86.setReg,SectorLisp.X86.storeWord,SectorLisp.X86.setMemory,SectorLisp.X86.writeOperand,
      InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

theorem fullImageGc_fresh_pair_returned_noGrant (kind : FullImageGcFreshPairKind) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false) (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageGcFreshPairReturned kind profiles before).bus (fullImageGcFreshPairReturned kind profiles before).inputs.hold = none := by
  cases kind <;> simpa [BusControl.grantDecision,fullImageGcFreshPairReturned,InputControl.afterInstruction,fullImageGcFreshPairRetired,
    ExecutionPhases.retire,fullImageGcFreshPairWritten,ExecutionPhases.refreshed,FullImageGcFreshPairKind.world,OperandBus.refresh,OperandBus.ramPlatform,fullImageGcFreshPairData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageFreshTwoConsumed,
    FullImageGcFreshPairKind.instruction,Retirement.finishData,Retirement.needsQueueReset,unlocked] using noGrant

end SlispCompiler.Correctness
