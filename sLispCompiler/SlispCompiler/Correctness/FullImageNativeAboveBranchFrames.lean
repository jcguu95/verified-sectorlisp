import SlispCompiler.Correctness.FullImageNativeAboveBranchCore
import SlispCompiler.Correctness.FullImageConsReadResources

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_native_above_branch_returned_frame (kind : FullImageNativeAboveBranchKind) (queued : Bool)
    (profiles : ExecutionData.Profiles) (site : Nat) (before : InputControl.State Memory) :
    (fullImageNativeAboveBranchReturned kind queued profiles site before).bus.machine.arch=fullImageNativeAboveBranchArch kind before.bus.machine.arch ∧
    (fullImageNativeAboveBranchReturned kind queued profiles site before).bus.machine.arch.regs=before.bus.machine.arch.regs ∧
    (fullImageNativeAboveBranchReturned kind queued profiles site before).bus.machine.arch.segments=before.bus.machine.arch.segments ∧
    (fullImageNativeAboveBranchReturned kind queued profiles site before).bus.machine.arch.memory=before.bus.machine.arch.memory ∧
    (fullImageNativeAboveBranchReturned kind queued profiles site before).bus.machine.arch.flags=before.bus.machine.arch.flags ∧
    (fullImageNativeAboveBranchReturned kind queued profiles site before).world=before.bus.machine.arch.memory ∧
    (fullImageNativeAboveBranchReturned kind queued profiles site before).inputs=before.inputs := by
  have arch := fullImage_native_above_branch_returned_arch kind queued profiles site before
  refine ⟨arch,?_,?_,?_,?_,rfl,rfl⟩ <;> rw [arch] <;> rfl

theorem fullImage_native_above_branch_returned_queue (kind : FullImageNativeAboveBranchKind) (queued : Bool)
    (profiles : ExecutionData.Profiles) (site : Nat) (before : InputControl.State Memory) :
    (fullImageNativeAboveBranchReturned kind queued profiles site before).bus.machine.prefetch =
      if kind.taken before.bus.machine.arch then
        {bytes := [],nextOffset := (fullImageNativeAboveBranchArch kind before.bus.machine.arch).ip}
      else (fullImageNativeAboveBranchConsumed queued before.bus.machine site).prefetch := by
  cases choice : ControlFlow.conditionHolds before.bus.machine.arch.flags kind.condition <;>
    simp [FullImageNativeAboveBranchKind.taken,fullImageNativeAboveBranchReturned,fullImageNativeAboveBranchRetired,
      fullImageNativeAboveBranchData,InputControl.afterInstruction,ExecutionPhases.retire,ExecutionPhases.begin,
      ExecutionData.beginInstruction,FullImageNativeAboveBranchKind.decoded,Retirement.finishData,Retirement.needsQueueReset,
      Prefetch.reinitialize,choice]

theorem fullImage_native_above_branch_returned_control (kind : FullImageNativeAboveBranchKind) (queued : Bool)
    (profiles : ExecutionData.Profiles) (site : Nat) (before : InputControl.State Memory) :
    (fullImageNativeAboveBranchReturned kind queued profiles site before).bus.machine.busOwner=before.bus.machine.busOwner ∧
    (fullImageNativeAboveBranchReturned kind queued profiles site before).bus.machine.mode=.running ∧
    (fullImageNativeAboveBranchReturned kind queued profiles site before).previousReset=before.previousReset ∧
    (fullImageNativeAboveBranchReturned kind queued profiles site before).phase=before.phase ∧
    (fullImageNativeAboveBranchReturned kind queued profiles site before).bus.cycleActive=before.bus.cycleActive ∧
    (fullImageNativeAboveBranchReturned kind queued profiles site before).bus.acknowledge=before.bus.acknowledge ∧
    (fullImageNativeAboveBranchReturned kind queued profiles site before).bus.machine.locked=false ∧
    (fullImageNativeAboveBranchReturned kind queued profiles site before).bus.machine.pending.nmi=before.bus.machine.pending.nmi := by
  cases choice : ControlFlow.conditionHolds before.bus.machine.arch.flags kind.condition <;> cases queued <;> by_cases even : site%2=0
  all_goals simp [fullImageNativeAboveBranchReturned,fullImageNativeAboveBranchRetired,fullImageNativeAboveBranchData,
    InputControl.afterInstruction,ExecutionPhases.retire,ExecutionPhases.begin,ExecutionData.beginInstruction,
    fullImageNativeAboveBranchConsumed,fullImageFreshTwoConsumed,fullImageFreshOddPairConsumed,fullImageGcPairConsumed,
    FullImageNativeAboveBranchKind.decoded,Retirement.finishData,Retirement.needsQueueReset,
    Retirement.completedMode,Prefetch.reinitialize,choice,even]

theorem fullImage_native_above_branch_returned_decision (kind : FullImageNativeAboveBranchKind) (queued : Bool)
    (profiles : ExecutionData.Profiles) (site : Nat) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi=false) (noIntr : before.inputs.intr=false)
    (noTrap : before.bus.machine.arch.flags.trap=false) :
    InterruptControl.chooseBoundary (fullImageNativeAboveBranchReturned kind queued profiles site before).bus.machine.arch.flags
      (fullImageNativeAboveBranchReturned kind queued profiles site before).bus.machine.pending
      (fullImageNativeAboveBranchReturned kind queued profiles site before).bus.machine.recognition
      (fullImageNativeAboveBranchReturned kind queued profiles site before).inputs.intr=.executeNext := by
  cases choice : ControlFlow.conditionHolds before.bus.machine.arch.flags kind.condition <;> cases queued <;> by_cases even : site%2=0
  all_goals cases sampling : profiles.trapSampling <;>
    simp [fullImageNativeAboveBranchReturned,fullImageNativeAboveBranchRetired,fullImageNativeAboveBranchData,
      InputControl.afterInstruction,ExecutionPhases.retire,ExecutionPhases.begin,ExecutionData.beginInstruction,
      fullImageNativeAboveBranchConsumed,fullImageFreshTwoConsumed,fullImageFreshOddPairConsumed,fullImageGcPairConsumed,
      FullImageNativeAboveBranchKind.decoded,Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,
      Retirement.trapAt,Retirement.windowFor,Prefetch.reinitialize,fullImageNativeAboveBranchArch,ControlFlow.conditionalData,
      SectorLisp.X86.setIp,InterruptControl.chooseBoundary,choice,even,sampling,noNmi,noIntr,noTrap]

theorem fullImage_native_above_branch_returned_noGrant (kind : FullImageNativeAboveBranchKind) (queued : Bool)
    (profiles : ExecutionData.Profiles) (site : Nat) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked=false) (noGrant : BusControl.grantDecision before.bus before.inputs.hold=none) :
    BusControl.grantDecision (fullImageNativeAboveBranchReturned kind queued profiles site before).bus
      (fullImageNativeAboveBranchReturned kind queued profiles site before).inputs.hold=none := by
  cases choice : ControlFlow.conditionHolds before.bus.machine.arch.flags kind.condition <;> cases queued <;> by_cases even : site%2=0
  all_goals simpa [BusControl.grantDecision,fullImageNativeAboveBranchReturned,fullImageNativeAboveBranchRetired,fullImageNativeAboveBranchData,
    InputControl.afterInstruction,ExecutionPhases.retire,ExecutionPhases.begin,ExecutionData.beginInstruction,
    fullImageNativeAboveBranchConsumed,fullImageFreshTwoConsumed,fullImageFreshOddPairConsumed,fullImageGcPairConsumed,
    FullImageNativeAboveBranchKind.decoded,Retirement.finishData,Retirement.needsQueueReset,
    Prefetch.reinitialize,choice,FullImageNativeAboveBranchKind.taken,even,unlocked] using noGrant

theorem fullImage_native_above_branch_returned_ready (kind : FullImageNativeAboveBranchKind) (queued : Bool)
    (profiles : ExecutionData.Profiles) (site : Nat) (before : InputControl.State Memory)
    (pre : FullImageNativeEventReady before before) :
    FullImageNativeEventReady before (fullImageNativeAboveBranchReturned kind queued profiles site before) := by
  obtain ⟨arch,regs,segments,memory,flags,world,inputs⟩ := fullImage_native_above_branch_returned_frame kind queued profiles site before
  obtain ⟨owner,running,reset,phase,idle,ack,unlocked,nmi⟩ := fullImage_native_above_branch_returned_control kind queued profiles site before
  exact ⟨world.trans memory.symm,inputs,owner.trans pre.owner,running,by rw [inputs];exact pre.noReset,reset.trans pre.previousReset,
    phase.trans pre.boundary,idle.trans pre.idle,ack.trans pre.acknowledge,unlocked,nmi.trans pre.noNmi,by rw [inputs];exact pre.noIntr,
    by rw [flags];exact pre.noTrap,fullImage_native_above_branch_returned_noGrant kind queued profiles site before pre.unlocked pre.noGrant,
    fullImage_native_above_branch_returned_decision kind queued profiles site before pre.noNmi pre.noIntr pre.noTrap⟩


end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullImage_native_above_branch_returned_frame
#print axioms SlispCompiler.Correctness.fullImage_native_above_branch_returned_queue
#print axioms SlispCompiler.Correctness.fullImage_native_above_branch_returned_ready
