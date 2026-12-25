import SlispCompiler.Correctness.FullImageNativeCallExecutionResources
import SlispCompiler.Correctness.FullImageStackBoundaryLive
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
/- Actual CALL223/334 event, source-local callee resources and untouched original caller.
Aided by Muse Spark and Codex. -/
theorem fullImage_native_call_execution_resource_bios_events (queued : Bool) (world : SectorLisp.X86.BiosWorld)
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {limit reserve childReserve : Nat}
    {before : InputControl.State Memory} {site target : Nat}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (covered : 2+childReserve≤reserve) (dataFloor : 4098≤512+reserve)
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
      FullImageExecutionPre image semantic final.bus.machine.arch limit childReserve ∧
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
  have common : FullImageExecutionPre image semantic final.bus.machine.arch limit childReserve := by
    change FullImageExecutionPre image semantic (fullImageNativeCallReturned queued profiles site displacement before).bus.machine.arch _ _
    rw [arch]
    exact fullImage_native_call_execution_common displacement compiled pre covered
  have finalData : DataBytesLoaded image final.bus.machine.arch := by
    change DataBytesLoaded image (fullImageNativeCallReturned queued profiles site displacement before).bus.machine.arch
    rw [arch]
    exact fullImage_native_call_execution_data (childReserve:=childReserve) displacement compiled pre covered dataFloor data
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


end SlispCompiler.Correctness
