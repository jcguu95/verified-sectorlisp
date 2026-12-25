import SlispCompiler.Correctness.FullImageScannerBranchCore
import SlispCompiler.Correctness.FullImageConsReadResources

/- Actual scanner branches, including JBE76, fetched events and same machine endpoint.
aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_scanner_branch_returned_frame (displacement : Byte) (kind : FullImageScannerBranchKind) (queued : Bool)
    (profiles : ExecutionData.Profiles) (site : Nat) (before : InputControl.State Memory) :
    (fullImageScannerBranchReturned displacement kind queued profiles site before).bus.machine.arch=fullImageScannerBranchArch displacement kind before.bus.machine.arch ∧
    (fullImageScannerBranchReturned displacement kind queued profiles site before).bus.machine.arch.regs=before.bus.machine.arch.regs ∧
    (fullImageScannerBranchReturned displacement kind queued profiles site before).bus.machine.arch.segments=before.bus.machine.arch.segments ∧
    (fullImageScannerBranchReturned displacement kind queued profiles site before).bus.machine.arch.memory=before.bus.machine.arch.memory ∧
    (fullImageScannerBranchReturned displacement kind queued profiles site before).bus.machine.arch.flags=before.bus.machine.arch.flags ∧
    (fullImageScannerBranchReturned displacement kind queued profiles site before).world=before.bus.machine.arch.memory ∧
    (fullImageScannerBranchReturned displacement kind queued profiles site before).inputs=before.inputs := by
  have arch := fullImage_scanner_branch_returned_arch displacement kind queued profiles site before
  refine ⟨arch,?_,?_,?_,?_,rfl,rfl⟩ <;> rw [arch] <;> rfl

theorem fullImage_scanner_branch_returned_queue (displacement : Byte) (kind : FullImageScannerBranchKind) (queued : Bool)
    (profiles : ExecutionData.Profiles) (site : Nat) (before : InputControl.State Memory) :
    (fullImageScannerBranchReturned displacement kind queued profiles site before).bus.machine.prefetch =
      if kind.taken before.bus.machine.arch then
        {bytes := [],nextOffset := (fullImageScannerBranchArch displacement kind before.bus.machine.arch).ip}
      else (fullImageScannerBranchConsumed queued before.bus.machine site).prefetch := by
  cases choice : ControlFlow.conditionHolds before.bus.machine.arch.flags kind.condition <;>
    simp [FullImageScannerBranchKind.taken,fullImageScannerBranchReturned,fullImageScannerBranchRetired,
      fullImageScannerBranchData,InputControl.afterInstruction,ExecutionPhases.retire,ExecutionPhases.begin,
      ExecutionData.beginInstruction,FullImageScannerBranchKind.decoded,Retirement.finishData,Retirement.needsQueueReset,
      Prefetch.reinitialize,choice]

theorem fullImage_scanner_branch_returned_control (displacement : Byte) (kind : FullImageScannerBranchKind) (queued : Bool)
    (profiles : ExecutionData.Profiles) (site : Nat) (before : InputControl.State Memory) :
    (fullImageScannerBranchReturned displacement kind queued profiles site before).bus.machine.busOwner=before.bus.machine.busOwner ∧
    (fullImageScannerBranchReturned displacement kind queued profiles site before).bus.machine.mode=.running ∧
    (fullImageScannerBranchReturned displacement kind queued profiles site before).previousReset=before.previousReset ∧
    (fullImageScannerBranchReturned displacement kind queued profiles site before).phase=before.phase ∧
    (fullImageScannerBranchReturned displacement kind queued profiles site before).bus.cycleActive=before.bus.cycleActive ∧
    (fullImageScannerBranchReturned displacement kind queued profiles site before).bus.acknowledge=before.bus.acknowledge ∧
    (fullImageScannerBranchReturned displacement kind queued profiles site before).bus.machine.locked=false ∧
    (fullImageScannerBranchReturned displacement kind queued profiles site before).bus.machine.pending.nmi=before.bus.machine.pending.nmi := by
  cases choice : ControlFlow.conditionHolds before.bus.machine.arch.flags kind.condition <;> cases queued <;> by_cases even : site%2=0
  all_goals simp [fullImageScannerBranchReturned,fullImageScannerBranchRetired,fullImageScannerBranchData,
    InputControl.afterInstruction,ExecutionPhases.retire,ExecutionPhases.begin,ExecutionData.beginInstruction,
    fullImageScannerBranchConsumed,fullImageFreshTwoConsumed,fullImageFreshOddPairConsumed,fullImageGcPairConsumed,
    FullImageScannerBranchKind.decoded,Retirement.finishData,Retirement.needsQueueReset,
    Retirement.completedMode,Prefetch.reinitialize,choice,even]

theorem fullImage_scanner_branch_returned_decision (displacement : Byte) (kind : FullImageScannerBranchKind) (queued : Bool)
    (profiles : ExecutionData.Profiles) (site : Nat) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi=false) (noIntr : before.inputs.intr=false)
    (noTrap : before.bus.machine.arch.flags.trap=false) :
    InterruptControl.chooseBoundary (fullImageScannerBranchReturned displacement kind queued profiles site before).bus.machine.arch.flags
      (fullImageScannerBranchReturned displacement kind queued profiles site before).bus.machine.pending
      (fullImageScannerBranchReturned displacement kind queued profiles site before).bus.machine.recognition
      (fullImageScannerBranchReturned displacement kind queued profiles site before).inputs.intr=.executeNext := by
  cases choice : ControlFlow.conditionHolds before.bus.machine.arch.flags kind.condition <;> cases queued <;> by_cases even : site%2=0
  all_goals cases sampling : profiles.trapSampling <;>
    simp [fullImageScannerBranchReturned,fullImageScannerBranchRetired,fullImageScannerBranchData,
      InputControl.afterInstruction,ExecutionPhases.retire,ExecutionPhases.begin,ExecutionData.beginInstruction,
      fullImageScannerBranchConsumed,fullImageFreshTwoConsumed,fullImageFreshOddPairConsumed,fullImageGcPairConsumed,
      FullImageScannerBranchKind.decoded,Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,
      Retirement.trapAt,Retirement.windowFor,Prefetch.reinitialize,fullImageScannerBranchArch,ControlFlow.conditionalData,
      SectorLisp.X86.setIp,InterruptControl.chooseBoundary,choice,even,sampling,noNmi,noIntr,noTrap]

theorem fullImage_scanner_branch_returned_noGrant (displacement : Byte) (kind : FullImageScannerBranchKind) (queued : Bool)
    (profiles : ExecutionData.Profiles) (site : Nat) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked=false) (noGrant : BusControl.grantDecision before.bus before.inputs.hold=none) :
    BusControl.grantDecision (fullImageScannerBranchReturned displacement kind queued profiles site before).bus
      (fullImageScannerBranchReturned displacement kind queued profiles site before).inputs.hold=none := by
  cases choice : ControlFlow.conditionHolds before.bus.machine.arch.flags kind.condition <;> cases queued <;> by_cases even : site%2=0
  all_goals simpa [BusControl.grantDecision,fullImageScannerBranchReturned,fullImageScannerBranchRetired,fullImageScannerBranchData,
    InputControl.afterInstruction,ExecutionPhases.retire,ExecutionPhases.begin,ExecutionData.beginInstruction,
    fullImageScannerBranchConsumed,fullImageFreshTwoConsumed,fullImageFreshOddPairConsumed,fullImageGcPairConsumed,
    FullImageScannerBranchKind.decoded,Retirement.finishData,Retirement.needsQueueReset,
    Prefetch.reinitialize,choice,FullImageScannerBranchKind.taken,even,unlocked] using noGrant

theorem fullImage_scanner_branch_returned_ready (displacement : Byte) (kind : FullImageScannerBranchKind) (queued : Bool)
    (profiles : ExecutionData.Profiles) (site : Nat) (before : InputControl.State Memory)
    (pre : FullImageNativeEventReady before before) :
    FullImageNativeEventReady before (fullImageScannerBranchReturned displacement kind queued profiles site before) := by
  obtain ⟨arch,regs,segments,memory,flags,world,inputs⟩ := fullImage_scanner_branch_returned_frame displacement kind queued profiles site before
  obtain ⟨owner,running,reset,phase,idle,ack,unlocked,nmi⟩ := fullImage_scanner_branch_returned_control displacement kind queued profiles site before
  exact ⟨world.trans memory.symm,inputs,owner.trans pre.owner,running,by rw [inputs];exact pre.noReset,reset.trans pre.previousReset,
    phase.trans pre.boundary,idle.trans pre.idle,ack.trans pre.acknowledge,unlocked,nmi.trans pre.noNmi,by rw [inputs];exact pre.noIntr,
    by rw [flags];exact pre.noTrap,fullImage_scanner_branch_returned_noGrant displacement kind queued profiles site before pre.unlocked pre.noGrant,
    fullImage_scanner_branch_returned_decision displacement kind queued profiles site before pre.noNmi pre.noIntr pre.noTrap⟩


end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullImage_scanner_branch_returned_ready
