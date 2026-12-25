import SlispCompiler.Correctness.FullImageNativeJneCore
import SlispCompiler.Correctness.FullImageConsReadResources

set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_native_jne_returned_frame (queued : Bool)
    (profiles : ExecutionData.Profiles) (site : Nat) (before : InputControl.State Memory) :
    (fullImageNativeJneReturned  queued profiles site before).bus.machine.arch=fullImageNativeJneArch  before.bus.machine.arch ∧
    (fullImageNativeJneReturned  queued profiles site before).bus.machine.arch.regs=before.bus.machine.arch.regs ∧
    (fullImageNativeJneReturned  queued profiles site before).bus.machine.arch.segments=before.bus.machine.arch.segments ∧
    (fullImageNativeJneReturned  queued profiles site before).bus.machine.arch.memory=before.bus.machine.arch.memory ∧
    (fullImageNativeJneReturned  queued profiles site before).bus.machine.arch.flags=before.bus.machine.arch.flags ∧
    (fullImageNativeJneReturned  queued profiles site before).world=before.bus.machine.arch.memory ∧
    (fullImageNativeJneReturned  queued profiles site before).inputs=before.inputs := by
  have arch := fullImage_native_jne_returned_arch  queued profiles site before
  refine ⟨arch,?_,?_,?_,?_,rfl,rfl⟩ <;> rw [arch] <;> rfl

theorem fullImage_native_jne_returned_queue (queued : Bool)
    (profiles : ExecutionData.Profiles) (site : Nat) (before : InputControl.State Memory) :
    (fullImageNativeJneReturned  queued profiles site before).bus.machine.prefetch =
      if fullImageNativeJneTaken before.bus.machine.arch then
        {bytes := [],nextOffset := (fullImageNativeJneArch  before.bus.machine.arch).ip}
      else (fullImageNativeJneConsumed queued before.bus.machine site).prefetch := by
  cases choice : ControlFlow.conditionHolds before.bus.machine.arch.flags .ne <;>
    simp [fullImageNativeJneTaken,fullImageNativeJneReturned,fullImageNativeJneRetired,
      fullImageNativeJneData,InputControl.afterInstruction,ExecutionPhases.retire,ExecutionPhases.begin,
      ExecutionData.beginInstruction,fullImageNativeJneDecoded,Retirement.finishData,Retirement.needsQueueReset,
      Prefetch.reinitialize,choice]

theorem fullImage_native_jne_returned_control (queued : Bool)
    (profiles : ExecutionData.Profiles) (site : Nat) (before : InputControl.State Memory) :
    (fullImageNativeJneReturned  queued profiles site before).bus.machine.busOwner=before.bus.machine.busOwner ∧
    (fullImageNativeJneReturned  queued profiles site before).bus.machine.mode=.running ∧
    (fullImageNativeJneReturned  queued profiles site before).previousReset=before.previousReset ∧
    (fullImageNativeJneReturned  queued profiles site before).phase=before.phase ∧
    (fullImageNativeJneReturned  queued profiles site before).bus.cycleActive=before.bus.cycleActive ∧
    (fullImageNativeJneReturned  queued profiles site before).bus.acknowledge=before.bus.acknowledge ∧
    (fullImageNativeJneReturned  queued profiles site before).bus.machine.locked=false ∧
    (fullImageNativeJneReturned  queued profiles site before).bus.machine.pending.nmi=before.bus.machine.pending.nmi := by
  cases choice : ControlFlow.conditionHolds before.bus.machine.arch.flags .ne <;> cases queued <;> by_cases even : site%2=0
  all_goals simp [fullImageNativeJneReturned,fullImageNativeJneRetired,fullImageNativeJneData,
    InputControl.afterInstruction,ExecutionPhases.retire,ExecutionPhases.begin,ExecutionData.beginInstruction,
    fullImageNativeJneConsumed,fullImageFreshTwoConsumed,fullImageFreshOddPairConsumed,fullImageGcPairConsumed,
    fullImageNativeJneDecoded,Retirement.finishData,Retirement.needsQueueReset,
    Retirement.completedMode,Prefetch.reinitialize,choice,fullImageNativeJneTaken,even]

theorem fullImage_native_jne_returned_decision (queued : Bool)
    (profiles : ExecutionData.Profiles) (site : Nat) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi=false) (noIntr : before.inputs.intr=false)
    (noTrap : before.bus.machine.arch.flags.trap=false) :
    InterruptControl.chooseBoundary (fullImageNativeJneReturned  queued profiles site before).bus.machine.arch.flags
      (fullImageNativeJneReturned  queued profiles site before).bus.machine.pending
      (fullImageNativeJneReturned  queued profiles site before).bus.machine.recognition
      (fullImageNativeJneReturned  queued profiles site before).inputs.intr=.executeNext := by
  cases choice : ControlFlow.conditionHolds before.bus.machine.arch.flags .ne <;> cases queued <;> by_cases even : site%2=0
  all_goals cases sampling : profiles.trapSampling <;>
    simp [fullImageNativeJneReturned,fullImageNativeJneRetired,fullImageNativeJneData,
      InputControl.afterInstruction,ExecutionPhases.retire,ExecutionPhases.begin,ExecutionData.beginInstruction,
      fullImageNativeJneConsumed,fullImageFreshTwoConsumed,fullImageFreshOddPairConsumed,fullImageGcPairConsumed,
      fullImageNativeJneDecoded,Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,
      Retirement.trapAt,Retirement.windowFor,Prefetch.reinitialize,fullImageNativeJneArch,ControlFlow.conditionalData,
      SectorLisp.X86.setIp,InterruptControl.chooseBoundary,choice,fullImageNativeJneTaken,even,sampling,noNmi,noIntr,noTrap]

theorem fullImage_native_jne_returned_noGrant (queued : Bool)
    (profiles : ExecutionData.Profiles) (site : Nat) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked=false) (noGrant : BusControl.grantDecision before.bus before.inputs.hold=none) :
    BusControl.grantDecision (fullImageNativeJneReturned  queued profiles site before).bus
      (fullImageNativeJneReturned  queued profiles site before).inputs.hold=none := by
  cases choice : ControlFlow.conditionHolds before.bus.machine.arch.flags .ne <;> cases queued <;> by_cases even : site%2=0
  all_goals simpa [BusControl.grantDecision,fullImageNativeJneReturned,fullImageNativeJneRetired,fullImageNativeJneData,
    InputControl.afterInstruction,ExecutionPhases.retire,ExecutionPhases.begin,ExecutionData.beginInstruction,
    fullImageNativeJneConsumed,fullImageFreshTwoConsumed,fullImageFreshOddPairConsumed,fullImageGcPairConsumed,
    fullImageNativeJneDecoded,Retirement.finishData,Retirement.needsQueueReset,
    Prefetch.reinitialize,choice,fullImageNativeJneTaken,even,unlocked] using noGrant

theorem fullImage_native_jne_returned_ready (queued : Bool)
    (profiles : ExecutionData.Profiles) (site : Nat) (before : InputControl.State Memory)
    (pre : FullImageNativeEventReady before before) :
    FullImageNativeEventReady before (fullImageNativeJneReturned  queued profiles site before) := by
  obtain ⟨arch,regs,segments,memory,flags,world,inputs⟩ := fullImage_native_jne_returned_frame  queued profiles site before
  obtain ⟨owner,running,reset,phase,idle,ack,unlocked,nmi⟩ := fullImage_native_jne_returned_control  queued profiles site before
  exact ⟨world.trans memory.symm,inputs,owner.trans pre.owner,running,by rw [inputs];exact pre.noReset,reset.trans pre.previousReset,
    phase.trans pre.boundary,idle.trans pre.idle,ack.trans pre.acknowledge,unlocked,nmi.trans pre.noNmi,by rw [inputs];exact pre.noIntr,
    by rw [flags];exact pre.noTrap,fullImage_native_jne_returned_noGrant  queued profiles site before pre.unlocked pre.noGrant,
    fullImage_native_jne_returned_decision  queued profiles site before pre.noNmi pre.noIntr pre.noTrap⟩

/-- One actual branch execution supplies the same Core successor and source,
data, all caller words, actual control and taken/non-taken queue. -/
theorem fullImage_native_jne_execution (queued : Bool)
    {site : Nat} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {limit reserve : Nat} {localEnvironment : Ptr} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (bytes : FullImageNativeJneBytes  before.bus.machine site)
    (fixed : before.bus.machine.arch.segments .cs=0x2000) (bound : site+2≤65536) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site)
    (queue : before.bus.machine.prefetch.bytes=if queued then [0x75] else [])
    (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued=true → site%2=1) (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final : InputControl.State Memory, ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch=SectorLisp.X86.RuntimeCore.execute false fullImageNativeJneInstruction 2 before.bus.machine.arch ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      final.bus.machine.prefetch=(if fullImageNativeJneTaken before.bus.machine.arch then
        {bytes := [],nextOffset := (fullImageNativeJneArch  before.bus.machine.arch).ip}
        else (fullImageNativeJneConsumed queued before.bus.machine site).prefetch) ∧
      (∀ offset : Word, SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageNativeEventReady before final := by
  let final := fullImageNativeJneReturned  queued profiles site before
  have run := fullImage_native_jne_event_step  queued profiles haltProfile waitProfile bytes fixed bound queue next oddQueued ready.owner
    platform ready.world ready.running ready.noReset ready.previousReset ready.boundary ready.idle ready.acknowledge ready.decision
  have core := fullImage_native_jne_returned_core  queued profiles site before bytes entry
  obtain ⟨arch,regs,segments,memory,flags,world,inputs⟩ := fullImage_native_jne_returned_frame  queued profiles site before
  have common := pre.readonly_control memory segments regs (by rw [flags])
  have loaded : DataBytesLoaded image final.bus.machine.arch := by intro i byte member;rw [memory];exact data i byte member
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    unfold SectorLisp.X86.loadWord;rw [memory,segments]
  exact ⟨final,_,run,core,arch.trans (fullImage_native_jne_arch _),common,loaded,
    fullImage_native_jne_returned_queue  queued profiles site before,words,fullImage_native_jne_returned_ready  queued profiles site before ready⟩

end SlispCompiler.Correctness
