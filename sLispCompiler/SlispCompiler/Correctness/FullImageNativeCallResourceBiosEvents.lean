import SlispCompiler.Correctness.FullImageNativeCallResources
import SlispCompiler.Correctness.FullImageStackBoundaryLive
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
/- Actual CALL223/334 event, source-local callee resources and untouched original caller.
Aided by Muse Spark and Codex. -/
theorem fullImage_native_call_source_resource_bios_events (queued : Bool) (world : SectorLisp.X86.BiosWorld)
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {limit sourceReserve spareReserve : Nat} {localEnvironment : Ptr}
    {before : InputControl.State Memory} {site target : Nat}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit (15906+sourceReserve+spareReserve) localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (loaded : NativeSourceLiteralLoaded image before.bus.machine.arch site ([0xe8]++relativeBytes target (site+3)))
    (cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (fixed : before.bus.machine.arch.segments .cs=0x2000) (bound : site+3≤65536)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site)
    (queue : before.bus.machine.prefetch.bytes=if queued then [0xe8] else [])
    (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued=true → site%2=1) (platform : environment.platform=OperandBus.ramPlatform)
    (ready : FullImageNativeEventReady before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 1 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 1 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=nativeNearCallState before.bus.machine.arch site target ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 target ∧ final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=BitVec.ofNat 16 (site+3) ∧
      final.bus.machine.prefetch.bytes=[] ∧ final.bus.machine.prefetch.nextOffset=final.bus.machine.arch.ip ∧
      final.world=final.bus.machine.arch.memory ∧ final.inputs=before.inputs ∧
      FullImageCallPre image semantic final.bus.machine.arch limit (15904+sourceReserve+spareReserve) localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧ FullImageStackBoundary final.bus.machine.arch ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  let displacement : Word := BitVec.ofNat 16 (target+65536-(site+3))
  let final := fullImageNativeCallReturned queued profiles site displacement before
  have run := fullImage_native_call_event_step queued profiles haltProfile waitProfile
    (fullImage_native_call_bytes_of_loaded loaded cs) fixed bound queue next oddQueued ready.owner platform ready.world
    ready.running ready.noReset ready.previousReset ready.boundary ready.idle ready.acknowledge ready.decision ready.noGrant
  obtain ⟨arch,queueEq,cursorEq,worldEq,inputs⟩ := fullImage_native_call_returned_frame queued profiles site displacement before
  have exactArch : final.bus.machine.arch=nativeNearCallState before.bus.machine.arch site target := by
    change (fullImageNativeCallReturned queued profiles site displacement before).bus.machine.arch=_
    rw [arch]
    exact native_nearCall_execute bound entry
  have cpu : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch := by
    rw [exactArch];exact native_nearCall_target_cpu loaded cs bound entry
  have core : SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch :=
    SectorLisp.X86.ArchitectureCore.base_step_lift cpu
  have steps : SectorLisp.X86.RuntimeCore.Steps 1 before.bus.machine.arch final.bus.machine.arch := .succ cpu (.zero _)
  have frame := native_nearCall_state_frame before.bus.machine.arch site target
  have ip : final.bus.machine.arch.ip=BitVec.ofNat 16 target := by rw [exactArch];exact frame.1
  have cursor : final.bus.machine.prefetch.nextOffset=final.bus.machine.arch.ip := by
    have destination := resolvedRuntimePatch_execute_ip before.bus.machine.arch site target bound entry
    change before.bus.machine.arch.ip+3+displacement=BitVec.ofNat 16 target at destination
    exact cursorEq.trans (destination.trans ip.symm)
  have coherent : final.world=final.bus.machine.arch.memory := by
    rw [worldEq,arch];rfl
  have common : FullImageCallPre image semantic final.bus.machine.arch limit (15904+sourceReserve+spareReserve) localEnvironment := by
    change FullImageCallPre image semantic (fullImageNativeCallReturned queued profiles site displacement before).bus.machine.arch _ _ _
    rw [arch]
    exact fullImage_native_call_common displacement compiled pre (by omega)
  have finalData : DataBytesLoaded image final.bus.machine.arch := by
    change DataBytesLoaded image (fullImageNativeCallReturned queued profiles site displacement before).bus.machine.arch
    rw [arch]
    exact fullImage_native_call_data (childReserve:=15904+sourceReserve+spareReserve) displacement compiled pre (by omega) (by omega) data
  have ss : before.bus.machine.arch.segments .ss=0x7c0 := by
    rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have words (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bounded : offset.toNat+1<32768) :
      SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    change SectorLisp.X86.loadWord (fullImageNativeCallReturned queued profiles site displacement before).bus.machine.arch .ss offset=_
    rw [arch]
    exact fullImage_native_call_caller_word displacement ss (by have := pre.room.lower;omega) pre.room.upper above bounded
  have quiet := fullImage_native_call_returned_quiet queued site displacement profiles before ready
  exact ⟨final,_,.next run (.refl _),steps,.succ core (.zero _),SectorLisp.X86.bios_execution_base_steps steps world,
    exactArch,ip,by rw [exactArch];exact frame.2.1,by rw [exactArch];exact frame.2.2.2.2.2,queueEq,cursor,coherent,inputs,common,finalData,fullCompile_initial_stack_boundary compiled finalData common.dataSegment,words,quiet⟩

/-- Both actual compiled CALL sites construct this same event/CPU/BIOS
execution; target and pushed return word are outputs, not caller assumptions. -/
theorem fullCompile_native_application_call_source_resource_bios_events (applyRoute queued : Bool) (world : SectorLisp.X86.BiosWorld)
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {limit sourceReserve spareReserve : Nat} {localEnvironment : Ptr}
    {before : InputControl.State Memory} {node site : Nat} {head tail : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (original : image.initialHeap.toList[node]?=some (head,tail))
    (notQuote : (head == .atom 12)=false) (notCond : (head == .atom 18)=false)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit (15906+sourceReserve+spareReserve) localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (found : lookupLabel image.labels (1000+node)=.ok site)
    (cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (site+(if applyRoute then 52 else 43)))
    (queue : before.bus.machine.prefetch.bytes=if queued then [0xe8] else [])
    (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if applyRoute then 52 else 43)+(if queued then 1 else 0)))
    (oddQueued : queued=true → (site+(if applyRoute then 52 else 43))%2=1)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 1 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 1 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=nativeNearCallState before.bus.machine.arch (site+(if applyRoute then 52 else 43)) (if applyRoute then 334 else 223) ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (if applyRoute then 334 else 223) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=BitVec.ofNat 16 (site+(if applyRoute then 55 else 46)) ∧
      final.bus.machine.prefetch.bytes=[] ∧ final.bus.machine.prefetch.nextOffset=final.bus.machine.arch.ip ∧
      final.world=final.bus.machine.arch.memory ∧ final.inputs=before.inputs ∧
      FullImageCallPre image semantic final.bus.machine.arch limit (15904+sourceReserve+spareReserve) localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧ FullImageStackBoundary final.bus.machine.arch ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨bound,pushLiteral,evlis,middle,applyCall,gc⟩ := fullCompile_native_source_application_loaded compiled nodeBound original notQuote notCond pre.nativeCode found
  have literal : NativeSourceLiteralLoaded image before.bus.machine.arch (site+(if applyRoute then 52 else 43))
      ([0xe8]++relativeBytes (if applyRoute then 334 else 223) (site+(if applyRoute then 52 else 43)+3)) := by
    cases applyRoute <;> simpa [Nat.add_assoc] using (by assumption)
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  have callBound : site+(if applyRoute then 52 else 43)+3≤65536 := by cases applyRoute <;> simp_all <;> omega
  have result := fullImage_native_call_source_resource_bios_events queued world profiles haltProfile waitProfile compiled pre data literal cs fixed callBound entry queue next oddQueued platform ready
  cases applyRoute <;> simpa [Nat.add_assoc] using result

end SlispCompiler.Correctness
