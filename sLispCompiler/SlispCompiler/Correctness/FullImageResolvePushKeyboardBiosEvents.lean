import SlispCompiler.Correctness.FullImagePrintBootWordKeyboardFrame
import SlispCompiler.Correctness.FullImageResolveCode
import SlispCompiler.Correctness.FullImageFreshPushSiEvents
import SlispCompiler.Correctness.FullImageTeletypeStubLoaded
import SlispCompiler.Correctness.FullImageRegisterPushResources
import SlispCompiler.Correctness.FullImageNativeEventReady
import SectorLisp.X86.BiosExecution
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
/-- Actual pinned runtime329 PUSH SI, with a constructed bus epoch and
SAME CPU/Core/BIOS endpoint, charged stack reserve, loaded data and caller frame.
No chosen successor or successful execution is an input. -/
theorem fullCompile_resolve_push_keyboard_bios_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve childReserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    {keyboardCursor : SectorLisp.X86.Word}
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (floor : 4098≤(before.bus.machine.arch.regs .sp).toNat) (covered : 2+childReserve≤reserve)
    (entry : before.bus.machine.arch.ip=329)
    (queue : before.bus.machine.prefetch.bytes=[])
    (next : before.bus.machine.prefetch.nextOffset=before.bus.machine.arch.ip)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=fullImageFreshPushSiArch before.bus.machine.arch ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=before.bus.machine.arch.regs .si ∧
      FullImageCallPre image semantic final.bus.machine.arch limit childReserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageNativeEventReady before final ∧
      final.bus.machine.prefetch.bytes=[] ∧ final.bus.machine.prefetch.nextOffset=330 ∧
      final.bus.machine.arch.ip=330 ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  have window := fullCompile_resolve_originalWindow compiled pre.runtimeWrites (offset:=329) (length:=1) (by decide) (by decide)
  have opcode : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine)=0x56 := by
    rw [fullImageRetCodeAddress,next,entry,pre.codeSegment];exact window 0 (by decide)
  let final := fullImageFreshPushSiReturned profiles before
  have run := fullImage_fresh_push_si_event_step profiles haltProfile waitProfile queue opcode ready.owner platform ready.world
    ready.running ready.noReset ready.previousReset ready.boundary ready.idle ready.acknowledge ready.decision ready.noGrant
  have arch : final.bus.machine.arch=fullImageFreshPushSiArch before.bus.machine.arch := rfl
  have cpu : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch := by
    have core := fullImage_fresh_push_si_returned_core profiles before next opcode
    have fetched : SectorLisp.X86.fetch before.bus.machine.arch=86::(SectorLisp.X86.fetch before.bus.machine.arch).drop 1 := by
      change (before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) (before.bus.machine.arch.ip+0))).toNat::_=_
      have byte : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) before.bus.machine.arch.ip)=0x56 := by simpa only [fullImageRetCodeAddress,next] using opcode
      have zero : before.bus.machine.arch.ip+0=before.bus.machine.arch.ip := BitVec.add_zero _
      rw [zero,byte];rfl
    have decoded : SectorLisp.X86.RuntimeCore.decode (SectorLisp.X86.fetch before.bus.machine.arch)=some (.base (.base (.core (.push (.reg .si)))),1) := by rw [fetched];rfl
    exact SectorLisp.X86.ArchitectureCore.base_step_restrict decoded core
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
  have aligned : (PrefetchBus.target before.bus.machine).aligned=false := by
    rw [PrefetchBus.target,next,entry,pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];decide
  have q : final.bus.machine.prefetch.bytes=[] := by
    change (fullImageRetFreshConsumed before.bus.machine).prefetch.bytes=[];simp [fullImageRetFreshConsumed,aligned]
  have c : final.bus.machine.prefetch.nextOffset=330 := by
    change (fullImageRetFreshConsumed before.bus.machine).prefetch.nextOffset=330;simp [fullImageRetFreshConsumed,aligned,next,entry]
  have ip : final.bus.machine.arch.ip=330 := by change before.bus.machine.arch.ip+1=330;rw [entry];rfl
  have fw : FullImageTeletypeStubLoaded final.bus.machine.arch := by
    change FullImageTeletypeStubLoaded (SectorLisp.X86.execute (.push (.reg .si)) 1 before.bus.machine.arch)
    exact (fullImage_teletype_stub_stack_store stub ss layout.upper (before.bus.machine.arch.regs .si)).memory_frame rfl
  have finalKeyboard : FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
    exact (keyboard.boot_word (offset:=before.bus.machine.arch.regs .sp-2)
      (value:=before.bus.machine.arch.regs .si) ss (by rw [number];have := pre.room.upper;omega)).memory_frame rfl
  exact ⟨final,_,run,cpu,core,bios,arch,fullImage_register_push_saved .si (by decide) _,common,loadedData,
    fun offset above bounded => fullImage_register_push_caller_word .si (by decide) ss lower pre.room.upper above bounded,quiet,q,c,ip,fw,quiet.fresh q (c.trans ip.symm),finalKeyboard⟩
end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_resolve_push_keyboard_bios_events
