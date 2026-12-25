import SlispCompiler.Correctness.FullImageNativeSourceHeaderCpuPrefix
import SlispCompiler.Correctness.FullImageFreshPushSiEvents
import SlispCompiler.Correctness.FullImageRegisterPushResources
import SlispCompiler.Correctness.FullImageNativeEventReady
import SectorLisp.X86.BiosExecution
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
/-- Actual compiler source label PUSH SI, with a constructed bus epoch and
SAME CPU/Core/BIOS endpoint, charged stack reserve, loaded data and caller frame.
No static header equality or successful execution is an input. -/
theorem fullCompile_native_source_push_bios_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {node site limit reserve childReserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (floor : 4098≤(before.bus.machine.arch.regs .sp).toNat) (covered : 2+childReserve≤reserve)
    (found : lookupLabel image.labels (1000+node)=.ok site)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site)
    (queue : before.bus.machine.prefetch.bytes=[])
    (next : before.bus.machine.prefetch.nextOffset=before.bus.machine.arch.ip)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=nativeSourceCellAfterPush before.bus.machine.arch ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=before.bus.machine.arch.regs .si ∧
      FullImageCallPre image semantic final.bus.machine.arch limit childReserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageNativeEventReady before final ∧
      final.bus.machine.prefetch.bytes=(fullImageRetFreshConsumed before.bus.machine).prefetch.bytes ∧
      final.bus.machine.prefetch.nextOffset=(fullImageRetFreshConsumed before.bus.machine).prefetch.nextOffset := by
  obtain ⟨actual,actualFound,base,bytes⟩ := fullCompile_nativeSourceCellPushMovCode compiled node nodeBound
  have same : actual=site := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have loaded := nativeSourceCellPushLoaded_of_code base
    (by simpa [List.take_take] using congrArg (fun b : List Byte => b.take 1) bytes) pre.nativeCode
  have fetched := fetch_nativeSourceCellPush loaded pre.codeSegment entry
  have opcode : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine)=0x56 := by
    simpa [fullImageRetCodeAddress,next,pre.codeSegment,entry,NativeSourceCellPushLoaded] using loaded
  let final := fullImageFreshPushSiReturned profiles before
  have run := fullImage_fresh_push_si_event_step profiles haltProfile waitProfile queue opcode ready.owner platform ready.world
    ready.running ready.noReset ready.previousReset ready.boundary ready.idle ready.acknowledge ready.decision ready.noGrant
  have arch : final.bus.machine.arch=nativeSourceCellAfterPush before.bus.machine.arch := rfl
  have cpu : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch := by
    rw [arch];exact nativeSourceCell_push_step_cpu loaded pre.codeSegment entry
  have core := fullImage_fresh_push_si_returned_core profiles before next opcode
  have bios : SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] :=
    .cpu cpu (.zero _ world)
  have common : FullImageCallPre image semantic final.bus.machine.arch limit childReserve localEnvironment :=
    fullImage_register_push_resources .si (by decide) compiled pre covered
  have ss : before.bus.machine.arch.segments .ss=0x7c0 := by
    rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have lower : 2≤(before.bus.machine.arch.regs .sp).toNat := by have := pre.room.lower;omega
  have number : (before.bus.machine.arch.regs .sp-2).toNat=(before.bus.machine.arch.regs .sp).toNat-2 := SectorLisp.X86.word_decrement_toNat (before.bus.machine.arch.regs .sp) 2 lower
  have layout : FullImageDataStackWordLayout before.bus.machine.arch (before.bus.machine.arch.regs .sp-2) :=
    ⟨pre.representation.runtime.evaluation.heap.ds,ss,by rw [number];have := pre.room.lower;omega,
      by rw [number];have := pre.room.upper;omega⟩
  have loadedData : DataBytesLoaded image final.bus.machine.arch := by
    intro i byte member
    change (SectorLisp.X86.execute (.push (.reg .si)) 1 before.bus.machine.arch).memory _=byte
    rw [(fullImage_register_push_resources_frame .si (by decide) before.bus.machine.arch).2.2.2.2.2.2.2.2]
    exact (data.fullImage_stack_store compiled layout (by rw [number];have := pre.room.lower;omega) (value:=before.bus.machine.arch.regs .si)) i byte member
  have control := fullImage_fresh_push_si_returned_control profiles before
  have frame := fullImage_fresh_push_si_returned_frame profiles before
  have quiet : FullImageNativeEventReady before final :=
    ⟨rfl,rfl,control.1.trans ready.owner,control.2.1,ready.noReset,control.2.2.1.trans ready.previousReset,
      control.2.2.2.1.trans ready.boundary,control.2.2.2.2.1.trans ready.idle,control.2.2.2.2.2.1.trans ready.acknowledge,
      control.2.2.2.2.2.2.1,control.2.2.2.2.2.2.2.trans ready.noNmi,ready.noIntr,
      (congrArg (fun f => f.trap) frame.2.2.2.2.2.2.1).trans ready.noTrap,
      fullImage_fresh_push_si_returned_noGrant profiles before ready.unlocked ready.noGrant,
      fullImage_fresh_push_si_returned_decision profiles before ready.noNmi ready.noIntr ready.noTrap⟩
  exact ⟨final,_,run,cpu,core,bios,arch,fullImage_register_push_saved .si (by decide) _,common,loadedData,
    fun offset above bounded => fullImage_register_push_caller_word .si (by decide) ss lower pre.room.upper above bounded,quiet,frame.1,frame.2.1⟩
end SlispCompiler.Correctness
