import SlispCompiler.Correctness.FullImageNativePopSiExecutionResources
import SlispCompiler.Correctness.FullImageInternCandidateBytes

set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

/- Actual compiler search30 POP SI, with its natural prefetch queue and
procedure-independent resources. 
Aided by Muse Spark and Codex. -/
theorem FullImageNativeEventReady.at_final
    {before final : InputControl.State Memory}
    (ready : FullImageNativeEventReady before final) :
    FullImageNativeEventReady final final :=
  {ready with inputs := rfl}

theorem fullCompile_intern_search_pop_source_bios_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target scratch limit reserve : Nat} {token : List Byte}
    {keyboardCursor : Word} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (found : lookupLabel image.labels 30=.ok target)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 target)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (tokenRep : SectorLisp.X86.ScratchTokenRep before.bus.machine.arch scratch token)
    (queue : before.bus.machine.prefetch.bytes=(if target%2=0 then [] else [0x5e]))
    (cursor : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+(if target%2=0 then 0 else 1)))
    (platform : environment.platform=OperandBus.ramPlatform)
    (ready : FullImageNativeEventReady before before) :
    ∃ final event,
      final=fullImageNativePopSiReturned (decide (target%2≠0)) profiles before ∧
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=SectorLisp.X86.execute (.pop .si) 1 before.bus.machine.arch ∧
      final.bus.machine.arch.regs .si=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      final.bus.machine.arch.ip=before.bus.machine.arch.ip+1 ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.flags=before.bus.machine.arch.flags ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit (reserve+2) ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageNativeEventReady before final ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨actual,next,actualFound,_,base,popWindow,_,_,_,_⟩ := fullCompile_nativeInternCandidateCode compiled
  have same : actual=target := by
    rw [found] at actualFound
    exact (Except.ok.inj actualFound).symm
  subst actual
  have literal : NativeSourceLiteralLoaded image before.bus.machine.arch target [0x5e] :=
    NativeSourceLiteralLoaded.of_code base popWindow pre.nativeCode
  have byte := literal 0 0x5e (by decide)
  rw [←pre.codeSegment] at byte
  have opcode : before.bus.machine.arch.memory
      (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) before.bus.machine.arch.ip)=0x5e := by
    simpa only [Nat.add_zero,entry] using byte
  let queued : Bool := decide (target%2≠0)
  have queueInput : before.bus.machine.prefetch.bytes=if queued then [0x5e] else [] := by
    by_cases even : target%2=0 <;> simpa [queued,even] using queue
  have nextOffset : before.bus.machine.prefetch.nextOffset=
      before.bus.machine.arch.ip+(if queued then 1 else 0) := by
    by_cases even : target%2=0 <;> simpa [queued,even,entry,BitVec.ofNat_add] using cursor
  obtain ⟨event,run,cpu,core,bios,arch,resources,sourceReady,_,_⟩ :=
    fullImage_native_pop_si_execution_resources queued world profiles haltProfile waitProfile
      pre upper opcode queueInput nextOffset platform ready
  let final := fullImageNativePopSiReturned queued profiles before
  have memory : final.bus.machine.arch.memory=before.bus.machine.arch.memory := by rw [arch];rfl
  have segments : final.bus.machine.arch.segments=before.bus.machine.arch.segments := by rw [arch];rfl
  have tokenPost : SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token := by
    refine ⟨tokenRep.bound,tokenRep.nonzero,?_,?_⟩
    · intro i inside;rw [memory,segments];exact tokenRep.bytes i inside
    · rw [memory,segments];exact tokenRep.terminator
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=
      SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    unfold SectorLisp.X86.loadWord;rw [memory,segments]
  exact ⟨final,event,rfl,run,cpu,core,bios,arch,by rw [arch];rfl,by rw [arch];rfl,
    by rw [arch];rfl,memory,segments,by rw [arch];rfl,resources,tokenPost,words,
    sourceReady,keyboard.memory_frame memory⟩

end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.FullImageNativeEventReady.at_final
#print axioms SlispCompiler.Correctness.fullCompile_intern_search_pop_source_bios_events
