import SlispCompiler.Correctness.FullImageNativeBranchCore
import SlispCompiler.Correctness.FullImageConsReadResources

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_native_branch_returned_frame (kind : FullImageNativeBranchKind) (queued : Bool)
    (profiles : ExecutionData.Profiles) (site : Nat) (before : InputControl.State Memory) :
    (fullImageNativeBranchReturned kind queued profiles site before).bus.machine.arch=fullImageNativeBranchArch kind before.bus.machine.arch ∧
    (fullImageNativeBranchReturned kind queued profiles site before).bus.machine.arch.regs=before.bus.machine.arch.regs ∧
    (fullImageNativeBranchReturned kind queued profiles site before).bus.machine.arch.segments=before.bus.machine.arch.segments ∧
    (fullImageNativeBranchReturned kind queued profiles site before).bus.machine.arch.memory=before.bus.machine.arch.memory ∧
    (fullImageNativeBranchReturned kind queued profiles site before).bus.machine.arch.flags=before.bus.machine.arch.flags ∧
    (fullImageNativeBranchReturned kind queued profiles site before).world=before.bus.machine.arch.memory ∧
    (fullImageNativeBranchReturned kind queued profiles site before).inputs=before.inputs := by
  have arch := fullImage_native_branch_returned_arch kind queued profiles site before
  refine ⟨arch,?_,?_,?_,?_,rfl,rfl⟩ <;> rw [arch] <;> rfl

theorem fullImage_native_branch_returned_queue (kind : FullImageNativeBranchKind) (queued : Bool)
    (profiles : ExecutionData.Profiles) (site : Nat) (before : InputControl.State Memory) :
    (fullImageNativeBranchReturned kind queued profiles site before).bus.machine.prefetch =
      if kind.taken before.bus.machine.arch then
        {bytes := [],nextOffset := (fullImageNativeBranchArch kind before.bus.machine.arch).ip}
      else (fullImageNativeBranchConsumed queued before.bus.machine site).prefetch := by
  cases choice : ControlFlow.conditionHolds before.bus.machine.arch.flags kind.condition <;>
    simp [FullImageNativeBranchKind.taken,fullImageNativeBranchReturned,fullImageNativeBranchRetired,
      fullImageNativeBranchData,InputControl.afterInstruction,ExecutionPhases.retire,ExecutionPhases.begin,
      ExecutionData.beginInstruction,FullImageNativeBranchKind.decoded,Retirement.finishData,Retirement.needsQueueReset,
      Prefetch.reinitialize,choice]

theorem fullImage_native_branch_returned_control (kind : FullImageNativeBranchKind) (queued : Bool)
    (profiles : ExecutionData.Profiles) (site : Nat) (before : InputControl.State Memory) :
    (fullImageNativeBranchReturned kind queued profiles site before).bus.machine.busOwner=before.bus.machine.busOwner ∧
    (fullImageNativeBranchReturned kind queued profiles site before).bus.machine.mode=.running ∧
    (fullImageNativeBranchReturned kind queued profiles site before).previousReset=before.previousReset ∧
    (fullImageNativeBranchReturned kind queued profiles site before).phase=before.phase ∧
    (fullImageNativeBranchReturned kind queued profiles site before).bus.cycleActive=before.bus.cycleActive ∧
    (fullImageNativeBranchReturned kind queued profiles site before).bus.acknowledge=before.bus.acknowledge ∧
    (fullImageNativeBranchReturned kind queued profiles site before).bus.machine.locked=false ∧
    (fullImageNativeBranchReturned kind queued profiles site before).bus.machine.pending.nmi=before.bus.machine.pending.nmi := by
  cases choice : ControlFlow.conditionHolds before.bus.machine.arch.flags kind.condition <;> cases queued <;> by_cases even : site%2=0
  all_goals simp [fullImageNativeBranchReturned,fullImageNativeBranchRetired,fullImageNativeBranchData,
    InputControl.afterInstruction,ExecutionPhases.retire,ExecutionPhases.begin,ExecutionData.beginInstruction,
    fullImageNativeBranchConsumed,fullImageFreshTwoConsumed,fullImageFreshOddPairConsumed,fullImageGcPairConsumed,
    FullImageNativeBranchKind.decoded,Retirement.finishData,Retirement.needsQueueReset,
    Retirement.completedMode,Prefetch.reinitialize,choice,FullImageNativeBranchKind.taken,even]

theorem fullImage_native_branch_returned_decision (kind : FullImageNativeBranchKind) (queued : Bool)
    (profiles : ExecutionData.Profiles) (site : Nat) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi=false) (noIntr : before.inputs.intr=false)
    (noTrap : before.bus.machine.arch.flags.trap=false) :
    InterruptControl.chooseBoundary (fullImageNativeBranchReturned kind queued profiles site before).bus.machine.arch.flags
      (fullImageNativeBranchReturned kind queued profiles site before).bus.machine.pending
      (fullImageNativeBranchReturned kind queued profiles site before).bus.machine.recognition
      (fullImageNativeBranchReturned kind queued profiles site before).inputs.intr=.executeNext := by
  cases choice : ControlFlow.conditionHolds before.bus.machine.arch.flags kind.condition <;> cases queued <;> by_cases even : site%2=0
  all_goals cases sampling : profiles.trapSampling <;>
    simp [fullImageNativeBranchReturned,fullImageNativeBranchRetired,fullImageNativeBranchData,
      InputControl.afterInstruction,ExecutionPhases.retire,ExecutionPhases.begin,ExecutionData.beginInstruction,
      fullImageNativeBranchConsumed,fullImageFreshTwoConsumed,fullImageFreshOddPairConsumed,fullImageGcPairConsumed,
      FullImageNativeBranchKind.decoded,Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,
      Retirement.trapAt,Retirement.windowFor,Prefetch.reinitialize,fullImageNativeBranchArch,ControlFlow.conditionalData,
      SectorLisp.X86.setIp,InterruptControl.chooseBoundary,choice,FullImageNativeBranchKind.taken,even,sampling,noNmi,noIntr,noTrap]

theorem fullImage_native_branch_returned_noGrant (kind : FullImageNativeBranchKind) (queued : Bool)
    (profiles : ExecutionData.Profiles) (site : Nat) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked=false) (noGrant : BusControl.grantDecision before.bus before.inputs.hold=none) :
    BusControl.grantDecision (fullImageNativeBranchReturned kind queued profiles site before).bus
      (fullImageNativeBranchReturned kind queued profiles site before).inputs.hold=none := by
  cases choice : ControlFlow.conditionHolds before.bus.machine.arch.flags kind.condition <;> cases queued <;> by_cases even : site%2=0
  all_goals simpa [BusControl.grantDecision,fullImageNativeBranchReturned,fullImageNativeBranchRetired,fullImageNativeBranchData,
    InputControl.afterInstruction,ExecutionPhases.retire,ExecutionPhases.begin,ExecutionData.beginInstruction,
    fullImageNativeBranchConsumed,fullImageFreshTwoConsumed,fullImageFreshOddPairConsumed,fullImageGcPairConsumed,
    FullImageNativeBranchKind.decoded,Retirement.finishData,Retirement.needsQueueReset,
    Prefetch.reinitialize,choice,FullImageNativeBranchKind.taken,even,unlocked] using noGrant

theorem fullImage_native_branch_returned_ready (kind : FullImageNativeBranchKind) (queued : Bool)
    (profiles : ExecutionData.Profiles) (site : Nat) (before : InputControl.State Memory)
    (pre : FullImageNativeEventReady before before) :
    FullImageNativeEventReady before (fullImageNativeBranchReturned kind queued profiles site before) := by
  obtain ⟨arch,regs,segments,memory,flags,world,inputs⟩ := fullImage_native_branch_returned_frame kind queued profiles site before
  obtain ⟨owner,running,reset,phase,idle,ack,unlocked,nmi⟩ := fullImage_native_branch_returned_control kind queued profiles site before
  exact ⟨world.trans memory.symm,inputs,owner.trans pre.owner,running,by rw [inputs];exact pre.noReset,reset.trans pre.previousReset,
    phase.trans pre.boundary,idle.trans pre.idle,ack.trans pre.acknowledge,unlocked,nmi.trans pre.noNmi,by rw [inputs];exact pre.noIntr,
    by rw [flags];exact pre.noTrap,fullImage_native_branch_returned_noGrant kind queued profiles site before pre.unlocked pre.noGrant,
    fullImage_native_branch_returned_decision kind queued profiles site before pre.noNmi pre.noIntr pre.noTrap⟩

/-- One actual branch execution supplies the same Core successor and source,
data, all caller words, actual control and taken/non-taken queue. -/
theorem fullImage_native_branch_execution (kind : FullImageNativeBranchKind) (queued : Bool)
    {site : Nat} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {limit reserve : Nat} {localEnvironment : Ptr} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (bytes : FullImageNativeBranchBytes kind before.bus.machine site)
    (fixed : before.bus.machine.arch.segments .cs=0x2000) (bound : site+2≤65536) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site)
    (queue : before.bus.machine.prefetch.bytes=if queued then [kind.opcode] else [])
    (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued=true → site%2=1) (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final : InputControl.State Memory, ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch=SectorLisp.X86.RuntimeCore.execute false kind.coreInstruction 2 before.bus.machine.arch ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      final.bus.machine.prefetch=(if kind.taken before.bus.machine.arch then
        {bytes := [],nextOffset := (fullImageNativeBranchArch kind before.bus.machine.arch).ip}
        else (fullImageNativeBranchConsumed queued before.bus.machine site).prefetch) ∧
      (∀ offset : Word, SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageNativeEventReady before final := by
  let final := fullImageNativeBranchReturned kind queued profiles site before
  have run := fullImage_native_branch_event_step kind queued profiles haltProfile waitProfile bytes fixed bound queue next oddQueued ready.owner
    platform ready.world ready.running ready.noReset ready.previousReset ready.boundary ready.idle ready.acknowledge ready.decision
  have core := fullImage_native_branch_returned_core kind queued profiles site before bytes entry
  obtain ⟨arch,regs,segments,memory,flags,world,inputs⟩ := fullImage_native_branch_returned_frame kind queued profiles site before
  have common := pre.readonly_control memory segments regs (by rw [flags])
  have loaded : DataBytesLoaded image final.bus.machine.arch := by intro i byte member;rw [memory];exact data i byte member
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    unfold SectorLisp.X86.loadWord;rw [memory,segments]
  exact ⟨final,_,run,core,arch.trans (fullImage_native_branch_arch _ _),common,loaded,
    fullImage_native_branch_returned_queue kind queued profiles site before,words,fullImage_native_branch_returned_ready kind queued profiles site before ready⟩

end SlispCompiler.Correctness
