import SlispCompiler.Correctness.FullImageNativeTestAxFrames
import SlispCompiler.Correctness.FullImageNativeJumpResources
import SlispCompiler.Correctness.FullImageBackwardBranchFrames
import SlispCompiler.Correctness.FullImageNativeRejectOperandEvents
import SlispCompiler.Correctness.FullImageAssocRetResources

/- Current heap/caller execution interfaces. Original conditional proofs and
the loader snapshot remain unchanged. Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_native_test_ax_live_execution (queued : Bool) {site : Nat} {auxiliary : Bool}
    {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {limit reserve : Nat} {localEnvironment : Ptr} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (bytes : FullImageNativeTestAxBytes before.bus.machine site)
    (fixed : before.bus.machine.arch.segments .cs=0x2000) (bound : site+2≤65536) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site)
    (queue : before.bus.machine.prefetch.bytes=if queued then [0x85] else [])
    (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued=true → site%2=1) (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final : InputControl.State Memory, ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch=SectorLisp.X86.RuntimeCore.execute auxiliary nativeLabel5TestInstruction 2 before.bus.machine.arch ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      final.bus.machine.prefetch=(fullImageNativeTestAxConsumed queued before.bus.machine site).prefetch ∧
      (∀ offset : Word, SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageNativeEventReady before final := by
  let final := fullImageNativeTestAxReturned queued profiles site auxiliary before
  have run := fullImage_native_test_ax_event_step (auxiliary := auxiliary) queued profiles haltProfile waitProfile bytes fixed bound queue next oddQueued ready.owner
    platform ready.world ready.running ready.noReset ready.previousReset ready.boundary ready.idle ready.acknowledge ready.decision
  have core := fullImage_native_test_ax_returned_core queued profiles site auxiliary before bytes entry
  obtain ⟨arch,prefetch,regs,segments,memory,ip,world,inputs⟩ := fullImage_native_test_ax_returned_frame profiles queued site auxiliary before
  have direction : final.bus.machine.arch.flags.direction=before.bus.machine.arch.flags.direction := by rw [arch];rfl
  have common := pre.readonly_control memory segments regs direction
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    unfold SectorLisp.X86.loadWord;rw [memory,segments]
  exact ⟨final,_,run,core,arch.trans (fullImage_native_test_ax_arch _ _),common,prefetch,words,
    fullImage_native_test_ax_returned_ready queued profiles site auxiliary before ready⟩

theorem fullImage_native_jump_live_resources (queued : Bool) {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {site target limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (loaded : NativeGcRelativeJumpLoaded image before.bus.machine.arch site target)
    (cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (fixed : before.bus.machine.arch.segments .cs=0x2000) (bound : site+3≤65536)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site)
    (queue : before.bus.machine.prefetch.bytes=if queued then [0xe9] else [])
    (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued=true → site%2=1) (platform : environment.platform=OperandBus.ramPlatform)
    (ready : FullImageNativeEventReady before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 1 before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch=SectorLisp.X86.setIp before.bus.machine.arch (BitVec.ofNat 16 target) ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  let displacement : Word := BitVec.ofNat 16 (target+65536-(site+3))
  let final := fullImageNearJumpReturned profiles displacement before
  have run := fullImage_native_jump_event_step queued profiles haltProfile waitProfile (fullImage_native_jump_bytes_of_loaded loaded cs)
    fixed bound queue next oddQueued ready.owner platform ready.world ready.running ready.noReset ready.previousReset ready.boundary ready.idle ready.acknowledge ready.decision
  rw [fullImage_native_jump_returned_eq] at run
  have core := fullImage_native_jump_returned_core queued profiles site target before loaded cs entry
  have ip := fullImage_native_jump_returned_ip queued profiles site target before bound entry
  rw [fullImage_native_jump_returned_eq] at core ip
  obtain ⟨queueEq,cursorEq,ipEq,regs,segments,memory,flags,world,inputs⟩ := fullImageNearJump_returned_frame profiles displacement before
  obtain ⟨owner,running,reset,phase,idle,ack,unlocked,nmi⟩ := fullImageNearJump_returned_control profiles displacement before
  have arch : final.bus.machine.arch=SectorLisp.X86.setIp before.bus.machine.arch (BitVec.ofNat 16 target) := by
    change SectorLisp.X86.setIp before.bus.machine.arch (before.bus.machine.arch.ip+3+displacement)=_
    have selected : before.bus.machine.arch.ip+3+displacement=BitVec.ofNat 16 target := ip
    rw [selected]
  have common := pre.readonly_control memory segments regs (by rw [flags])
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    unfold SectorLisp.X86.loadWord;rw [memory,segments]
  have quiet : FullImageGcRecursiveEventQuiet before final :=
    ⟨world.trans memory.symm,inputs,queueEq,cursorEq.trans ipEq.symm,owner.trans ready.owner,running,
      by rw [inputs];exact ready.noReset,reset.trans ready.previousReset,phase.trans ready.boundary,idle.trans ready.idle,
      ack.trans ready.acknowledge,unlocked,nmi.trans ready.noNmi,by rw [inputs];exact ready.noIntr,by rw [flags];exact ready.noTrap,
      fullImageNearJump_returned_noGrant profiles displacement before ready.unlocked ready.noGrant,
      fullImageNearJump_returned_decision profiles displacement before ready.noNmi ready.noIntr ready.noTrap⟩
  exact ⟨final,_,.next run (.refl _),.succ core (.zero _),arch,common,words,quiet⟩

theorem fullImage_backward_branch_live_execution (kind : FullImageBackwardBranchKind) (queued : Bool)
    {site : Nat} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {limit reserve : Nat} {localEnvironment : Ptr} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (bytes : FullImageBackwardBranchBytes kind before.bus.machine site)
    (fixed : before.bus.machine.arch.segments .cs=0x2000) (bound : site+2≤65536) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site)
    (queue : before.bus.machine.prefetch.bytes=if queued then [kind.opcode] else [])
    (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued=true → site%2=1) (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final : InputControl.State Memory, ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch=SectorLisp.X86.RuntimeCore.execute false kind.coreInstruction 2 before.bus.machine.arch ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      final.bus.machine.prefetch=(if kind.taken before.bus.machine.arch then
        {bytes := [],nextOffset := (fullImageBackwardBranchArch kind before.bus.machine.arch).ip}
        else (fullImageBackwardBranchConsumed queued before.bus.machine site).prefetch) ∧
      (∀ offset : Word, SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageNativeEventReady before final := by
  let final := fullImageBackwardBranchReturned kind queued profiles site before
  have run := fullImage_backward_branch_event_step kind queued profiles haltProfile waitProfile bytes fixed bound queue next oddQueued ready.owner
    platform ready.world ready.running ready.noReset ready.previousReset ready.boundary ready.idle ready.acknowledge ready.decision
  have core := fullImage_backward_branch_returned_core kind queued profiles site before bytes entry
  obtain ⟨arch,regs,segments,memory,flags,world,inputs⟩ := fullImage_backward_branch_returned_frame kind queued profiles site before
  have common := pre.readonly_control memory segments regs (by rw [flags])
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    unfold SectorLisp.X86.loadWord;rw [memory,segments]
  exact ⟨final,_,run,core,arch.trans (fullImage_backward_branch_arch _ _),common,
    fullImage_backward_branch_returned_queue kind queued profiles site before,words,fullImage_backward_branch_returned_ready kind queued profiles site before ready⟩

theorem fullImage_native_pop_si_live_execution (queued : Bool)
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {limit reserve : Nat} {localEnvironment : Ptr} {environment : InterruptLifecycle.Environment Memory}
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (opcode : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) before.bus.machine.arch.ip)=0x5e)
    (queue : before.bus.machine.prefetch.bytes=if queued then [0x5e] else [])
    (next : before.bus.machine.prefetch.nextOffset=before.bus.machine.arch.ip+(if queued then 1 else 0))
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary (fullImageNativePopSiReturned queued profiles before)) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch (fullImageNativePopSiReturned queued profiles before).bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageNativePopSiReturned queued profiles before).bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch (fullImageNativePopSiReturned queued profiles before).bus.machine.arch world world [] ∧
      (fullImageNativePopSiReturned queued profiles before).bus.machine.arch=SectorLisp.X86.execute (.pop .si) 1 before.bus.machine.arch ∧
      FullImageCallPre image semantic (fullImageNativePopSiReturned queued profiles before).bus.machine.arch limit (reserve+2) localEnvironment ∧
      FullImageNativeEventReady before (fullImageNativePopSiReturned queued profiles before) ∧
      (fullImageNativePopSiReturned queued profiles before).bus.machine.prefetch.bytes=
        (if queued then [] else (fullImageRetFreshConsumed before.bus.machine).prefetch.bytes) ∧
      (fullImageNativePopSiReturned queued profiles before).bus.machine.prefetch.nextOffset=
        (if queued then before.bus.machine.prefetch.nextOffset else (fullImageRetFreshConsumed before.bus.machine).prefetch.nextOffset) := by
  have fetched : (SectorLisp.X86.fetch before.bus.machine.arch).take 1=[0x5e] := by
    unfold SectorLisp.X86.fetch
    rw [←List.map_take,show (List.range 6).take 1=[0] by decide]
    change [(before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) (before.bus.machine.arch.ip+(0#16)))).toNat]=[94]
    rw [BitVec.add_zero,opcode];rfl
  have decoded : SectorLisp.X86.ArchitectureCore.decode ([0x5e]++(SectorLisp.X86.fetch before.bus.machine.arch).drop 1)=
      some (.base (.base (.base (.core (.pop .si)))),1) := rfl
  rw [←fetched,List.take_append_drop] at decoded
  have arch : (fullImageNativePopSiReturned queued profiles before).bus.machine.arch=SectorLisp.X86.execute (.pop .si) 1 before.bus.machine.arch := by cases queued <;> rfl
  have cpu : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch (fullImageNativePopSiReturned queued profiles before).bus.machine.arch := by rw [arch];exact fullImageCons_base_cpu decoded
  have core : SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageNativePopSiReturned queued profiles before).bus.machine.arch := by rw [arch];exact ⟨_,1,decoded,.base false _ _ _⟩
  have common : FullImageCallPre image semantic (fullImageNativePopSiReturned queued profiles before).bus.machine.arch limit (reserve+2) localEnvironment := by rw [arch];exact pre.pop_si_restore upper
  cases queued
  · simp only [Bool.false_eq_true,↓reduceIte,BitVec.add_zero] at queue next
    have nextIP : before.bus.machine.prefetch.nextOffset=before.bus.machine.arch.ip := next.trans (BitVec.add_zero _)
    have actual : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine)=0x5e := by rw [fullImageRetCodeAddress,nextIP];exact opcode
    have run := fullImage_fresh_pop_si_event_step profiles haltProfile waitProfile queue actual ready.owner platform ready.world ready.running ready.noReset ready.previousReset ready.boundary ready.idle ready.acknowledge ready.decision ready.noGrant
    obtain ⟨bytes,cursor,sp,si,segments,memory,flags,ip⟩ := fullImage_fresh_pop_si_returned_frame profiles before
    obtain ⟨owner,running,reset,phase,idle,ack,unlocked,nmi⟩ := fullImage_fresh_pop_si_returned_control profiles before
    have quiet : FullImageNativeEventReady before (fullImageNativePopSiReturned false profiles before) :=
      ⟨memory.symm,rfl,owner.trans ready.owner,running,ready.noReset,reset.trans ready.previousReset,phase.trans ready.boundary,idle.trans ready.idle,ack.trans ready.acknowledge,unlocked,nmi.trans ready.noNmi,ready.noIntr,(congrArg (fun f => f.trap) flags).trans ready.noTrap,
        fullImage_fresh_pop_si_returned_noGrant profiles before ready.unlocked ready.noGrant,fullImage_fresh_pop_si_returned_decision profiles before ready.noNmi ready.noIntr ready.noTrap⟩
    exact ⟨_,run,cpu,core,.cpu cpu (.zero _ world),arch,common,quiet,bytes,cursor⟩
  · simp only [↓reduceIte] at queue next
    have run := fullImage_queued_pop_si_event_step profiles haltProfile waitProfile queue ready.owner platform ready.world ready.running ready.noReset ready.previousReset ready.boundary ready.idle ready.acknowledge ready.decision ready.noGrant
    obtain ⟨bytes,cursor,sp,si,segments,memory,flags,ip⟩ := fullImage_queued_pop_si_returned_frame profiles before
    obtain ⟨owner,running,reset,phase,idle,ack,unlocked,nmi⟩ := fullImage_queued_pop_si_returned_control profiles before
    have quiet : FullImageNativeEventReady before (fullImageNativePopSiReturned true profiles before) :=
      ⟨memory.symm,rfl,owner.trans ready.owner,running,ready.noReset,reset.trans ready.previousReset,phase.trans ready.boundary,idle.trans ready.idle,ack.trans ready.acknowledge,unlocked,nmi.trans ready.noNmi,ready.noIntr,(congrArg (fun f => f.trap) flags).trans ready.noTrap,
        fullImage_queued_pop_si_returned_noGrant profiles before ready.unlocked ready.noGrant,fullImage_queued_pop_si_returned_decision profiles before ready.noNmi ready.noIntr ready.noTrap⟩
    exact ⟨_,run,cpu,core,.cpu cpu (.zero _ world),arch,common,quiet,bytes,cursor⟩

theorem fullCompile_assoc_ret_live_execution {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImagePairlisQueuedQuiet before before 0xc3 387 388) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch=SectorLisp.X86.execute .ret 1 before.bus.machine.arch ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      (∀ reg,reg≠SectorLisp.X86.Reg.sp → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  let final := fullImageAssocRetReturned profiles before
  obtain ⟨run,core⟩ := fullCompile_assoc_ret_events profiles haltProfile waitProfile compiled pre.runtimeWrites pre.codeSegment platform quiet
  have arch : final.bus.machine.arch=SectorLisp.X86.execute .ret 1 before.bus.machine.arch := rfl
  have common := pre.return_control (final := final.bus.machine.arch) rfl rfl rfl upper rfl
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := rfl
  have finalQuiet : FullImageGcRecursiveEventQuiet before final :=
    ⟨rfl,rfl,rfl,rfl,quiet.owner,rfl,quiet.noReset,quiet.previousReset,quiet.boundary,quiet.idle,quiet.acknowledge,rfl,quiet.noNmi,quiet.noIntr,quiet.noTrap,
      fullImageAssocRetReturned_noGrant profiles before quiet.unlocked quiet.noGrant,
      fullImageAssocRetReturned_decision profiles before quiet.noNmi quiet.noIntr quiet.noTrap⟩
  refine ⟨final,_,run,core,arch,rfl,rfl,?_,common,words,finalQuiet⟩
  intro reg distinct
  rw [arch]
  simpa only [SectorLisp.X86.execute,SectorLisp.X86.setIp,SectorLisp.X86.setReg,distinct,ite_false]

end SlispCompiler.Correctness
