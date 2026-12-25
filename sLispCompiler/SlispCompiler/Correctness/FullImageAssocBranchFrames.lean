import SlispCompiler.Correctness.FullImageAssocBranchEvents
import SlispCompiler.Correctness.FullImageConsReadResources

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_assoc_branch_returned_frame (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImageAssocBranchReturned profiles before).bus.machine.arch=fullImageAssocBranchArch before.bus.machine.arch ∧
    (fullImageAssocBranchReturned profiles before).bus.machine.arch.regs=before.bus.machine.arch.regs ∧
    (fullImageAssocBranchReturned profiles before).bus.machine.arch.segments=before.bus.machine.arch.segments ∧
    (fullImageAssocBranchReturned profiles before).bus.machine.arch.memory=before.bus.machine.arch.memory ∧
    (fullImageAssocBranchReturned profiles before).bus.machine.arch.flags=before.bus.machine.arch.flags ∧
    (fullImageAssocBranchReturned profiles before).world=before.bus.machine.arch.memory ∧
    (fullImageAssocBranchReturned profiles before).inputs=before.inputs := by
  have arch := fullImage_assoc_branch_returned_arch profiles before
  refine ⟨arch,?_,?_,?_,?_,rfl,rfl⟩ <;> rw [arch] <;> rfl

theorem fullImage_assoc_branch_returned_queue (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImageAssocBranchReturned profiles before).bus.machine.prefetch =
      if (!before.bus.machine.arch.flags.zero) then
        {bytes := [],nextOffset := (fullImageAssocBranchArch before.bus.machine.arch).ip}
      else (fullImageGcPairConsumed before.bus.machine 382 0x3cf9).prefetch := by
  cases choice : before.bus.machine.arch.flags.zero <;>
    simp [ControlFlow.conditionHolds,fullImageAssocBranchReturned,fullImageAssocBranchRetired,
      fullImageAssocBranchData,InputControl.afterInstruction,ExecutionPhases.retire,ExecutionPhases.begin,
      ExecutionData.beginInstruction,fullImageAssocBranchDecoded,Retirement.finishData,Retirement.needsQueueReset,
      Prefetch.reinitialize,fullImageAssocBranchArch,ControlFlow.conditionalData,ControlFlow.conditionHolds,choice]

theorem fullImage_assoc_branch_returned_control (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImageAssocBranchReturned profiles before).bus.machine.busOwner=before.bus.machine.busOwner ∧
    (fullImageAssocBranchReturned profiles before).bus.machine.mode=.running ∧
    (fullImageAssocBranchReturned profiles before).previousReset=before.previousReset ∧
    (fullImageAssocBranchReturned profiles before).phase=before.phase ∧
    (fullImageAssocBranchReturned profiles before).bus.cycleActive=before.bus.cycleActive ∧
    (fullImageAssocBranchReturned profiles before).bus.acknowledge=before.bus.acknowledge ∧
    (fullImageAssocBranchReturned profiles before).bus.machine.locked=false ∧
    (fullImageAssocBranchReturned profiles before).bus.machine.pending.nmi=before.bus.machine.pending.nmi := by
  cases choice : before.bus.machine.arch.flags.zero
  all_goals simp [fullImageAssocBranchReturned,fullImageAssocBranchRetired,fullImageAssocBranchData,
    InputControl.afterInstruction,ExecutionPhases.retire,ExecutionPhases.begin,ExecutionData.beginInstruction,
    fullImageFreshTwoConsumed,fullImageFreshOddPairConsumed,fullImageGcPairConsumed,
    fullImageAssocBranchDecoded,Retirement.finishData,Retirement.needsQueueReset,
    Retirement.completedMode,Prefetch.reinitialize,choice,ControlFlow.conditionHolds]

theorem fullImage_assoc_branch_returned_decision (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi=false) (noIntr : before.inputs.intr=false)
    (noTrap : before.bus.machine.arch.flags.trap=false) :
    InterruptControl.chooseBoundary (fullImageAssocBranchReturned profiles before).bus.machine.arch.flags
      (fullImageAssocBranchReturned profiles before).bus.machine.pending
      (fullImageAssocBranchReturned profiles before).bus.machine.recognition
      (fullImageAssocBranchReturned profiles before).inputs.intr=.executeNext := by
  cases choice : before.bus.machine.arch.flags.zero
  all_goals cases sampling : profiles.trapSampling <;>
    simp [fullImageAssocBranchReturned,fullImageAssocBranchRetired,fullImageAssocBranchData,
      InputControl.afterInstruction,ExecutionPhases.retire,ExecutionPhases.begin,ExecutionData.beginInstruction,
      fullImageFreshTwoConsumed,fullImageFreshOddPairConsumed,fullImageGcPairConsumed,
      fullImageAssocBranchDecoded,Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,
      Retirement.trapAt,Retirement.windowFor,Prefetch.reinitialize,fullImageAssocBranchArch,ControlFlow.conditionalData,
      SectorLisp.X86.setIp,InterruptControl.chooseBoundary,choice,ControlFlow.conditionHolds,sampling,noNmi,noIntr,noTrap]

theorem fullImage_assoc_branch_returned_noGrant (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked=false) (noGrant : BusControl.grantDecision before.bus before.inputs.hold=none) :
    BusControl.grantDecision (fullImageAssocBranchReturned profiles before).bus
      (fullImageAssocBranchReturned profiles before).inputs.hold=none := by
  cases choice : before.bus.machine.arch.flags.zero
  all_goals simpa [BusControl.grantDecision,fullImageAssocBranchReturned,fullImageAssocBranchRetired,fullImageAssocBranchData,
    InputControl.afterInstruction,ExecutionPhases.retire,ExecutionPhases.begin,ExecutionData.beginInstruction,
    fullImageFreshTwoConsumed,fullImageFreshOddPairConsumed,fullImageGcPairConsumed,
    fullImageAssocBranchDecoded,Retirement.finishData,Retirement.needsQueueReset,
    Prefetch.reinitialize,choice,ControlFlow.conditionHolds,unlocked] using noGrant

theorem fullImage_assoc_branch_returned_ready (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (pre : FullImageNativeEventReady before before) :
    FullImageNativeEventReady before (fullImageAssocBranchReturned profiles before) := by
  obtain ⟨arch,regs,segments,memory,flags,world,inputs⟩ := fullImage_assoc_branch_returned_frame profiles before
  obtain ⟨owner,running,reset,phase,idle,ack,unlocked,nmi⟩ := fullImage_assoc_branch_returned_control profiles before
  exact ⟨world.trans memory.symm,inputs,owner.trans pre.owner,running,by rw [inputs];exact pre.noReset,reset.trans pre.previousReset,
    phase.trans pre.boundary,idle.trans pre.idle,ack.trans pre.acknowledge,unlocked,nmi.trans pre.noNmi,by rw [inputs];exact pre.noIntr,
    by rw [flags];exact pre.noTrap,fullImage_assoc_branch_returned_noGrant profiles before pre.unlocked pre.noGrant,
    fullImage_assoc_branch_returned_decision profiles before pre.noNmi pre.noIntr pre.noTrap⟩

/-- Actual JNE preserves full source/data/caller resources and real prefetch;
its source hit/miss contract is derived separately from the comparison ZF. -/
theorem fullCompile_assoc_branch_execution {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image) (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (platform : environment.platform=OperandBus.ramPlatform)
    (quiet : FullImagePairlisQueuedQuiet before before 0x75 381 382) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch=fullImageAssocBranchArch before.bus.machine.arch ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      final.bus.machine.prefetch=(if !before.bus.machine.arch.flags.zero then
        {bytes:=[],nextOffset:=(fullImageAssocBranchArch before.bus.machine.arch).ip}
        else (fullImageGcPairConsumed before.bus.machine 382 0x3cf9).prefetch) ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageNativeEventReady before final := by
  obtain ⟨run,core⟩ := fullCompile_assoc_branch_events profiles haltProfile waitProfile compiled pre.runtimeWrites pre.codeSegment platform quiet
  obtain ⟨arch,regs,segments,memory,flags,world,inputs⟩ := fullImage_assoc_branch_returned_frame profiles before
  have common := pre.readonly_control memory segments regs (congrArg SectorLisp.X86.Flags.direction flags)
  have loaded : DataBytesLoaded image (fullImageAssocBranchReturned profiles before).bus.machine.arch := by intro i byte member;rw [memory];exact data i byte member
  have words (offset : Word) : SectorLisp.X86.loadWord (fullImageAssocBranchReturned profiles before).bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    unfold SectorLisp.X86.loadWord;rw [memory,segments]
  exact ⟨fullImageAssocBranchReturned profiles before,_,run,core,arch,common,loaded,
    fullImage_assoc_branch_returned_queue profiles before,words,fullImage_assoc_branch_returned_ready profiles before quiet.toNativeReady⟩

end SlispCompiler.Correctness
