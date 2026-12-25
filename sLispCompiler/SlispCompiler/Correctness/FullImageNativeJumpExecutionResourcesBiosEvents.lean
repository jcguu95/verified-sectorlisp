import SlispCompiler.Correctness.FullImageNativeFallbackLiveControl
import SlispCompiler.Correctness.FullImageNativeGateCpuSteps
import SlispCompiler.Correctness.FullImageNativeSourceApplicationLoaded
import SlispCompiler.Correctness.FullImageConsReadResources
import SlispCompiler.Correctness.FullImageApplySourceExecutionFirmwareReturn
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 2000000
/- Actual native JMP preserves execution resources independently of DX after
Apply. Original heap/namespace/code/stack/caller contracts are retained; the
saved parent environment is restored by subsequent GC. Aided by Muse Spark and Codex. -/
theorem FullImageCallPre.atomic_same_sp_execution
    {image : Image} {input output : AssemblyConcrete.RuntimeEvalState} {before final : SectorLisp.X86.State}
    {limit reserve childReserve : Nat} {localEnvironment : Ptr}
    (pre : FullImageCallPre image input before limit reserve localEnvironment)
    (returned : FullImageExecutionPre image output final limit childReserve)
    (stack : final.regs .sp=before.regs .sp)
    (fields : output.eval.atomicFields=input.eval.atomicFields) :
    FullImageExecutionPre image output final limit reserve := by
  refine {returned with room:=⟨?_,?_,?_,?_⟩}
  · rw [stack];exact pre.room.lower
  · rw [stack];exact pre.room.upper
  · rw [stack];exact pre.room.spare
  · intro symbol car cdr found
    rw [fields] at found
    rw [stack];exact pre.room.atomic symbol car cdr found

theorem fullImage_native_jump_live_execution_resources (queued : Bool) {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {site target limit reserve : Nat}
    {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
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
      FullImageExecutionPre image semantic final.bus.machine.arch limit reserve ∧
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

theorem fullCompile_native_application_gc_entry_execution_bios_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {node site limit reserve : Nat} {head tail : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (original : image.initialHeap.toList[node]?=some (head,tail))
    (notQuote : (head == .atom 12)=false) (notCond : (head == .atom 18)=false)
    (found : lookupLabel image.labels (1000+node)=.ok site)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (site+55))
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 1 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=448 ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit reserve ∧
      DataBytesLoaded image final.bus.machine.arch ∧ FullImageStackBoundary final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨bound,prefixLiteral,evlisLiteral,middleLiteral,applyLiteral,gcLiteral⟩ :=
    fullCompile_native_source_application_loaded compiled nodeBound original notQuote notCond pre.nativeCode found
  have loaded : NativeGcRelativeJumpLoaded image before.bus.machine.arch (site+55) 448 := by
    intro i byte selected;exact gcLiteral i byte (by simpa [Nat.add_assoc] using selected)
  obtain ⟨final,events,run,core,arch,common,words,resumed⟩ :=
    fullImage_native_jump_live_execution_resources false profiles haltProfile waitProfile pre loaded pre.codeSegment
      (by rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl)
      (by omega) entry quiet.queue (by simpa using quiet.cursor.trans entry) (by simp) platform quiet.toNativeReady
  have cpu := fullImageConsCpu_single_restrict (fullImage_native_jump_target_cpu loaded pre.codeSegment (by omega) entry) core
  have finalData : DataBytesLoaded image final.bus.machine.arch := by rw [arch];exact data
  refine ⟨final,events,run,core,SectorLisp.X86.bios_execution_base_steps cpu world,
    ?_,?_,?_,?_,common,finalData,fullCompile_initial_stack_boundary compiled finalData common.dataSegment,words,resumed⟩ <;> rw [arch] <;> rfl

end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.FullImageCallPre.atomic_same_sp_execution
#print axioms SlispCompiler.Correctness.fullImage_native_jump_live_execution_resources
#print axioms SlispCompiler.Correctness.fullCompile_native_application_gc_entry_execution_bios_events
