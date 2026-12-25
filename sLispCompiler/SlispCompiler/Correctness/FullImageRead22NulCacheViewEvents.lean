import SlispCompiler.Correctness.FullImageRead22NulQueue
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Actual compiled NUL RAM event, original BP resources and natural XCHG queue.
aided by Muse Spark and Codex. -/
theorem fullCompile_read22_nul_cache_view_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target scratch limit reserve : Nat} {token : List Byte}
    {cache keyboardCursor : Word} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic (SectorLisp.X86.setReg before.bus.machine.arch .bp cache) limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (found : lookupLabel image.labels 22=.ok target)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+12))
    (tokenRep : SectorLisp.X86.TokenPrefixRep before.bus.machine.arch scratch token)
    (destination : before.bus.machine.arch.regs .di=BitVec.ofNat 16 (scratch+token.length))
    (heapScratch : 32768+4*semantic.eval.data.next≤(before.bus.machine.arch.regs .di).toNat)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=SectorLisp.X86.getTokenTerminate before.bus.machine.arch ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (target+14) ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧ final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.flags=before.bus.machine.arch.flags ∧
      FullImageExecutionPre image semantic (SectorLisp.X86.setReg final.bus.machine.arch .bp cache) limit reserve ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,offset.toNat+1<32768 → SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=
        SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.prefetch.bytes=(if target%2=0 then [] else [0x96]) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+14+(if target%2=0 then 0 else 1)) ∧
      FullImageNativeEventReady before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  let final := fullImageRead22NulReturned false profiles (target+12) before
  have cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment := pre.codeSegment
  obtain ⟨bound,loaded⟩ := fullCompile_read22_nul_code compiled pre.nativeCode cs found
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  have bytes : FullImageRead22NulBytes before.bus.machine (target+12) :=
    ⟨loaded 0 _ (by decide),by simpa only [Nat.add_assoc] using loaded 1 (0x3d : Byte) (by decide)⟩
  have run := fullImage_read22_nul_event_step false profiles haltProfile waitProfile bytes fixed (by omega)
    quiet.queue (by simpa only [Bool.false_eq_true,ite_false,Nat.add_zero] using quiet.cursor.trans entry)
    (by intro h;cases h) platform quiet.toNativeReady
  obtain ⟨arch,prefetch,regs,segments,flags,_,_⟩ := fullImage_read22_nul_returned_frame false profiles (target+12) before
  have canonical : final.bus.machine.arch=SectorLisp.X86.getTokenTerminate before.bus.machine.arch :=
    arch.trans (fullImage_read22_nul_arch _)
  obtain ⟨actual,error,actualFound,_,base,_,window⟩ := fullCompile_getToken_finish_bytes compiled
  have same : actual=target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have relative : target+12-image.layout.codeStart=target-image.layout.codeStart+12 := by omega
  have cpu : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch := by
    rw [canonical]
    exact fullImage_literal_two_runtime_step (b0:=0x88) (b1:=0x3d) (by omega)
      (by simpa [List.take_take,relative] using congrArg (List.take 2) window)
      pre.nativeCode cs entry (by decide) (by decide) (by intro tail;cases tail <;> rfl)
  obtain ⟨resources,keyboardFinal,tokenFinal,words⟩ :=
    fullImage_read22_nul_cache_view_resources compiled pre keyboard tokenRep destination heapScratch
  obtain ⟨queue,cursor⟩ := fullCompile_read22_nul_returned_queue profiles before compiled pre.nativeCode cs found
  refine ⟨final,_,run,cpu,SectorLisp.X86.ArchitectureCore.base_step_lift cpu,.cpu cpu (.zero _ world),canonical,?_,
    regs,segments,flags,?_,?_,?_,queue,cursor,
    fullImage_read22_nul_returned_ready false (target+12) profiles before quiet.toNativeReady,?_⟩
  · rw [canonical];change before.bus.machine.arch.ip+2=_
    rw [entry];simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+12) 2
  · rw [canonical];exact resources
  · rw [canonical];exact tokenFinal
  · rw [canonical];exact words
  · rw [canonical];exact keyboardFinal
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_read22_nul_cache_view_events
