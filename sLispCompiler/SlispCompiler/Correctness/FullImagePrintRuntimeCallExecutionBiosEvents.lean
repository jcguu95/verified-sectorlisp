import SlispCompiler.Correctness.FullImageNativeCallExecutionResourceBiosEvents
import SlispCompiler.Correctness.FullImagePrintRuntimeSitesCpu
import SlispCompiler.Correctness.FullImageTeletypeStubLoaded
import SlispCompiler.Correctness.FullImageNativeCallResourceBiosEvents

/- Real CALL128/142 to167 and CALL167 to149, current resource and stack actions.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullCompile_print_runtime_call_stub_execution_resource_bios_events (callSite : PrintRuntimeCallSite) (queued : Bool) (world : SectorLisp.X86.BiosWorld)
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {limit reserve childReserve : Nat}
    {before : InputControl.State Memory}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (covered : 2+childReserve≤reserve) (dataFloor : 4098≤512+reserve)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 callSite.offset)
    (queue : before.bus.machine.prefetch.bytes=if queued then [0xe8] else [])
    (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (callSite.offset+(if queued then 1 else 0)))
    (oddQueued : queued=true → callSite.offset%2=1) (platform : environment.platform=OperandBus.ramPlatform)
    (ready : FullImageNativeEventReady before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 1 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 1 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=nativeNearCallState before.bus.machine.arch callSite.offset callSite.target ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 callSite.target ∧ final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=BitVec.ofNat 16 (callSite.offset+3) ∧
      final.bus.machine.prefetch.bytes=[] ∧ final.bus.machine.prefetch.nextOffset=final.bus.machine.arch.ip ∧
      final.world=final.bus.machine.arch.memory ∧ final.inputs=before.inputs ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit childReserve ∧
      DataBytesLoaded image final.bus.machine.arch ∧ FullImageStackBoundary final.bus.machine.arch ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch := by
  have loaded := fullCompile_print_runtime_call_loaded callSite compiled pre.runtimeWrites
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  obtain ⟨final,events,run,cpu,core,bios,arch,ip,sp,saved,queue,cursor,worldFrame,inputs,common,loadedFinal,boundary,words,quiet⟩ :=
    fullImage_native_call_execution_resource_bios_events queued world profiles haltProfile waitProfile
      compiled pre covered dataFloor data loaded pre.codeSegment fixed (by cases callSite <;> decide)
      entry queue next oddQueued platform ready
  have ss : before.bus.machine.arch.segments .ss=0x7c0 := by
    rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have lower : 2≤(before.bus.machine.arch.regs .sp).toNat := by have := pre.room.lower;omega
  have offset : (before.bus.machine.arch.regs .sp-2).toNat=(before.bus.machine.arch.regs .sp).toNat-2 :=
    SectorLisp.X86.word_decrement_toNat _ 2 lower
  have stored := fullImage_teletype_stub_stack_store stub ss
    (show (before.bus.machine.arch.regs .sp-2).toNat+1<32768 by rw [offset];have := pre.room.upper;omega)
    (BitVec.ofNat 16 (callSite.offset+3))
  have stubFinal : FullImageTeletypeStubLoaded final.bus.machine.arch := stored.memory_frame (by rw [arch];rfl)
  exact ⟨final,events,run,cpu,core,bios,arch,ip,sp,saved,queue,cursor,worldFrame,inputs,common,loadedFinal,boundary,words,quiet,stubFinal⟩

end SlispCompiler.Correctness
