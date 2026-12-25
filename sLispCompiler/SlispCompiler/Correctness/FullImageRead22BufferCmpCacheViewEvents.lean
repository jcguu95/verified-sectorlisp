import SlispCompiler.Correctness.FullImageRead22BufferCmpFrames
import SlispCompiler.Correctness.FullImageExecutionReadonlyFrame
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Actual label22 CMP reads the live buffer scalar and preserves the original
BP resource view while retaining the real JA opcode. aided by Muse Spark and Codex. -/
theorem fullCompile_read22_buffer_cmp_cache_view_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target scratch limit reserve : Nat} {token : List Byte}
    {cache keyboardCursor : Word} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic (SectorLisp.X86.setReg before.bus.machine.arch .bp cache) limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (found : lookupLabel image.labels 22=.ok target)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 target)
    (tokenRep : SectorLisp.X86.TokenPrefixRep before.bus.machine.arch scratch token)
    (safe : (before.bus.machine.arch.regs .di).toNat≤(SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe).toNat)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=nativeGetTokenBufferCompared before.bus.machine.arch ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (target+4) ∧
      SectorLisp.X86.conditionHolds final.bus.machine.arch.flags .above=false ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧ final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      FullImageExecutionPre image semantic (SectorLisp.X86.setReg final.bus.machine.arch .bp cache) limit reserve ∧
      SectorLisp.X86.TokenPrefixRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.prefetch.bytes=(if target%2=0 then [] else [0x77]) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+4+(if target%2=0 then 0 else 1)) ∧
      FullImageNativeEventReady before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  let final := fullImageRead22BufferCmpReturned profiles (BitVec.ofNat 16 target) before
  have cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment := pre.codeSegment
  have run := fullCompile_read22_buffer_cmp_event_step profiles haltProfile waitProfile compiled pre.nativeCode cs found
    quiet.queue (quiet.cursor.trans entry) quiet.owner platform quiet.world quiet.running quiet.noReset quiet.previousReset
    quiet.boundary quiet.idle quiet.acknowledge quiet.decision quiet.noGrant
  obtain ⟨arch,prefetch,regs,segments,memory,ip,_,_⟩ := fullImage_read22_buffer_cmp_returned_frame profiles (BitVec.ofNat 16 target) before
  have canonical : final.bus.machine.arch=nativeGetTokenBufferCompared before.bus.machine.arch :=
    arch.trans (fullImage_read22_buffer_cmp_arch _)
  obtain ⟨actual,error,actualFound,_,base,whole,_⟩ := fullCompile_getToken_finish_bytes compiled
  have same : actual=target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have cpu : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch := by
    rw [canonical]
    exact fullImage_literal_four_runtime_step (b0:=0x3b) (b1:=0x3e) (b2:=0xfe) (b3:=0xff) base
      (by simpa [List.take_take,List.map_append,relativeBytes,wordBytes] using congrArg (List.take 4) whole)
      pre.nativeCode cs entry (by decide) (by decide) (by decide) (by decide) (by intro tail;rfl)
  have direction : final.bus.machine.arch.flags.direction=before.bus.machine.arch.flags.direction := by rw [canonical];rfl
  have resources : FullImageExecutionPre image semantic (SectorLisp.X86.setReg final.bus.machine.arch .bp cache) limit reserve :=
    pre.readonly_register_frame memory segments (by change final.bus.machine.arch.regs .cx=before.bus.machine.arch.regs .cx;rw [regs]) rfl
      (by change final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp;rw [regs])
      (by change final.bus.machine.arch.regs .bx=before.bus.machine.arch.regs .bx;rw [regs]) direction
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    unfold SectorLisp.X86.loadWord;rw [memory,segments]
  have tokenFinal : SectorLisp.X86.TokenPrefixRep final.bus.machine.arch scratch token := by
    refine ⟨tokenRep.bound,tokenRep.nonzero,?_⟩
    intro i inside;rw [memory,segments];exact tokenRep.bytes i inside
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  obtain ⟨bound,_⟩ := fullCompile_read22_buffer_cmp_code compiled pre.nativeCode cs found
  have aligned := fullImageCode_alignment before.bus.machine target fixed (by omega)
  obtain ⟨queue,cursor⟩ := fullCompile_read22_buffer_cmp_returned_queue profiles before compiled pre.nativeCode cs found
  have queueFinal : final.bus.machine.prefetch.bytes=(if target%2=0 then [] else [0x77]) := by
    simpa only [aligned,decide_eq_true_eq] using queue
  have cursorFinal : final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+4+(if target%2=0 then 0 else 1)) := by
    by_cases even : target%2=0
    · simpa [aligned,even] using cursor
    · simpa [aligned,even,Nat.add_assoc] using cursor
  exact ⟨final,_,run,cpu,SectorLisp.X86.ArchitectureCore.base_step_lift cpu,.cpu cpu (.zero _ world),canonical,
    by rw [ip,entry];exact BitVec.ofNat_add_ofNat target 4,
    by rw [canonical];exact nativeGetTokenBuffer_not_above _ safe,
    regs,memory,segments,resources,tokenFinal,words,queueFinal,cursorFinal,
    fullImage_read22_buffer_cmp_returned_ready profiles (BitVec.ofNat 16 target) before quiet.toNativeReady,
    keyboard.memory_frame memory⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_read22_buffer_cmp_cache_view_events
