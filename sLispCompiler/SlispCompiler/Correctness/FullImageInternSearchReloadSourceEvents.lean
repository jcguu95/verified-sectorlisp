import SlispCompiler.Correctness.FullImageInternSearchReloadPrefetch
import SlispCompiler.Correctness.FullImageNativePushSiExecutionResources
import SectorLisp.X86.InternCandidateReload
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 2000000
/- Actual compiler search30 POP/PUSH constructs its two bus events and
restores resources and all RAM. Aided by Muse Spark and Codex. -/
theorem fullCompile_intern_search_reload_source_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target limit reserve : Nat}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (found : lookupLabel image.labels 30=.ok target)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 target)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (queue : before.bus.machine.prefetch.bytes=(if target%2=0 then [] else [0x5e]))
    (cursor : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+(if target%2=0 then 0 else 1)))
    (platform : environment.platform=OperandBus.ramPlatform)
    (ready : FullImageNativeEventReady before before) :
    ∃ middle final first second,
      middle=fullImageNativePopSiReturned (decide (target%2≠0)) profiles before ∧
      final=fullImageNativePushSiReturned (decide (target%2=0)) profiles middle ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) [first,second] (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 2 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=SectorLisp.X86.internCandidateReload2 before.bus.machine.arch ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.flags=before.bus.machine.arch.flags ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp ∧
      final.bus.machine.arch.regs .si=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.ip=before.bus.machine.arch.ip+2 ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit reserve ∧
      FullImageNativeEventReady before final ∧
      final.bus.machine.prefetch.bytes=(if target%2=0 then [] else [0x89]) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+2+(if target%2=0 then 0 else 1)) := by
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
  let popQueued : Bool := decide (target%2≠0)
  have popQueue : before.bus.machine.prefetch.bytes=if popQueued then [0x5e] else [] := by
    by_cases even : target%2=0 <;> simpa [popQueued,even] using queue
  have popCursor : before.bus.machine.prefetch.nextOffset=before.bus.machine.arch.ip+(if popQueued then 1 else 0) := by
    by_cases even : target%2=0 <;> simpa [popQueued,even,entry,BitVec.ofNat_add] using cursor
  obtain ⟨first,popRun,popCpu,popCore,_,popArch,popResources,popReady,_,_⟩ :=
    fullImage_native_pop_si_execution_resources popQueued world profiles haltProfile waitProfile
      pre upper opcode popQueue popCursor platform ready
  let middle := fullImageNativePopSiReturned popQueued profiles before
  obtain ⟨pushQueue,pushCursor,pushOpcode⟩ := fullCompile_intern_search_pop_prefetch profiles compiled
    pre.nativeCode pre.codeSegment found entry cursor
  let pushQueued : Bool := decide (target%2=0)
  have pushQueueInput : middle.bus.machine.prefetch.bytes=if pushQueued then [0x56] else [] := by
    by_cases even : target%2=0 <;> simpa [middle,popQueued,pushQueued,even] using pushQueue
  have pushCursorInput : middle.bus.machine.prefetch.nextOffset=middle.bus.machine.arch.ip+(if pushQueued then 1 else 0) := by
    by_cases even : target%2=0 <;> simpa [middle,popQueued,pushQueued,even] using pushCursor
  obtain ⟨second,pushRun,pushCpu,pushCore,_,pushArch,pushResources,pushReady⟩ :=
    fullImage_native_push_si_execution_resources pushQueued world profiles haltProfile waitProfile
      compiled popResources (show 2+reserve≤reserve+2 by omega) pushOpcode pushQueueInput pushCursorInput platform popReady.at_final
  let final := fullImageNativePushSiReturned pushQueued profiles middle
  have arch : final.bus.machine.arch=SectorLisp.X86.internCandidateReload2 before.bus.machine.arch := by
    rw [pushArch,popArch];rfl
  have cancel (word : Word) : word+2-2=word := by
    apply BitVec.eq_of_toNat_eq
    have bound := word.isLt
    simp only [BitVec.toNat_add,BitVec.toNat_sub];omega
  have memory : final.bus.machine.arch.memory=before.bus.machine.arch.memory := by
    rw [arch]
    change SectorLisp.X86.write16 before.bus.machine.arch.memory
      (SectorLisp.X86.physical (before.bus.machine.arch.segments .ss) (before.bus.machine.arch.regs .sp+2-2))
      (SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp))=before.bus.machine.arch.memory
    rw [cancel];exact SectorLisp.X86.write16_read_back _ _
  have segments : final.bus.machine.arch.segments=before.bus.machine.arch.segments := by rw [arch];rfl
  have flags : final.bus.machine.arch.flags=before.bus.machine.arch.flags := by rw [arch];rfl
  have sp : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := by rw [arch];exact cancel _
  have si : final.bus.machine.arch.regs .si=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by rw [arch];rfl
  have ip : final.bus.machine.arch.ip=before.bus.machine.arch.ip+2 := by
    rw [arch];change before.bus.machine.arch.ip+1+1=before.bus.machine.arch.ip+2
    simp [BitVec.add_assoc]
  have finalReady : FullImageNativeEventReady before final := popReady.trans pushReady
  obtain ⟨finalQueue,finalCursor⟩ := fullCompile_intern_search_reload_prefetch profiles compiled pre.nativeCode pre.codeSegment found entry cursor
  exact ⟨middle,final,first,second,rfl,rfl,
    .next popRun (.next pushRun (.refl _)),
    .succ popCpu (.succ pushCpu (.zero _)),
    .succ popCore (.succ pushCore (.zero _)),
    .cpu popCpu (.cpu pushCpu (.zero _ world)),arch,memory,segments,flags,sp,si,ip,pushResources,finalReady,finalQueue,finalCursor⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_intern_search_reload_source_events
