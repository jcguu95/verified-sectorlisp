import SlispCompiler.Correctness.FullImageNativeCallCacheViewFrames
import SlispCompiler.Correctness.FullImageNativeCallBiosEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
/- Actual CALL event with explicit original BP view, token and keyboard resources.
Aided by Muse Spark and Codex. -/
theorem fullImage_native_call_cache_view_events (queued : Bool) (world : SectorLisp.X86.BiosWorld)
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {limit reserve childReserve scratch : Nat} {cache keyboardCursor : Word} {token : List Byte}
    {before : InputControl.State Memory} {site target : Nat}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic (SectorLisp.X86.setReg before.bus.machine.arch .bp cache) limit reserve)
    (covered : 2+childReserve≤reserve)
    (tokenRep : SectorLisp.X86.TokenPrefixRep before.bus.machine.arch scratch token) (high : 32768≤scratch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (loaded : NativeSourceLiteralLoaded image before.bus.machine.arch site ([0xe8]++relativeBytes target (site+3)))
    (cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (fixed : before.bus.machine.arch.segments .cs=0x2000) (bound : site+3≤65536)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site)
    (queue : before.bus.machine.prefetch.bytes=if queued then [0xe8] else [])
    (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued=true → site%2=1) (platform : environment.platform=OperandBus.ramPlatform)
    (ready : FullImageNativeEventReady before before) :
    ∃ final events,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 1 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 1 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=nativeNearCallState before.bus.machine.arch site target ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 target ∧ final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=BitVec.ofNat 16 (site+3) ∧
      final.bus.machine.prefetch.bytes=[] ∧ final.bus.machine.prefetch.nextOffset=final.bus.machine.arch.ip ∧
      final.world=final.bus.machine.arch.memory ∧ final.inputs=before.inputs ∧
      FullImageExecutionPre image semantic (SectorLisp.X86.setReg final.bus.machine.arch .bp cache) limit childReserve ∧
      SectorLisp.X86.TokenPrefixRep final.bus.machine.arch scratch token ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor ∧
      (∀ reg,reg≠.sp → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.flags=before.bus.machine.arch.flags ∧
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
  have common : FullImageExecutionPre image semantic (SectorLisp.X86.setReg final.bus.machine.arch .bp cache) limit childReserve := by
    change FullImageExecutionPre image semantic (SectorLisp.X86.setReg (fullImageNativeCallReturned queued profiles site displacement before).bus.machine.arch .bp cache) _ _
    rw [arch]
    exact fullImage_native_call_execution_cache_view displacement cache compiled pre covered
  have ss : before.bus.machine.arch.segments .ss=0x7c0 := by
    change (SectorLisp.X86.setReg before.bus.machine.arch .bp cache).segments .ss=0x7c0
    rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have words (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bounded : offset.toNat+1<32768) :
      SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    change SectorLisp.X86.loadWord (fullImageNativeCallReturned queued profiles site displacement before).bus.machine.arch .ss offset=_
    rw [arch]
    exact fullImage_native_call_caller_word displacement ss (by have lower : 512+reserve≤(before.bus.machine.arch.regs .sp).toNat := pre.room.lower;omega) pre.room.upper above bounded
  have ds : before.bus.machine.arch.segments .ds=0x7c0 := pre.representation.runtime.evaluation.heap.ds
  obtain ⟨tokenPost,keyboardPost⟩ := fullImage_native_call_token_keyboard displacement keyboard tokenRep ss ds
    (by have lower : 512+reserve≤(before.bus.machine.arch.regs .sp).toNat := pre.room.lower;omega) pre.room.upper high
  have tokenFinal : SectorLisp.X86.TokenPrefixRep final.bus.machine.arch scratch token := by rw [arch];exact tokenPost
  have keyboardFinal : FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by rw [arch];exact keyboardPost
  have regs (reg : SectorLisp.X86.Reg) (apart : reg≠.sp) : final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg := by
    rw [arch]
    change (if reg=.sp then _ else before.bus.machine.arch.regs reg)=_
    exact ite_eq_right apart
  have segments : final.bus.machine.arch.segments=before.bus.machine.arch.segments := by rw [arch];rfl
  have flags : final.bus.machine.arch.flags=before.bus.machine.arch.flags := by rw [arch];rfl
  have quiet := fullImage_native_call_returned_quiet queued site displacement profiles before ready
  exact ⟨final,_,run,steps,.succ core (.zero _),SectorLisp.X86.bios_execution_base_steps steps world,
    exactArch,ip,by rw [exactArch];exact frame.2.1,by rw [exactArch];exact frame.2.2.2.2.2,
    queueEq,cursor,coherent,inputs,common,tokenFinal,keyboardFinal,regs,segments,flags,words,quiet⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_native_call_cache_view_events
