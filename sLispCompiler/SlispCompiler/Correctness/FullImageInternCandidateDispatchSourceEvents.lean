import SlispCompiler.Correctness.FullImageInternCandidateBranchSourceEvents
import SlispCompiler.Correctness.FullImageInternJumpSearchResources
import SlispCompiler.Correctness.FullImageInternCandidateJumpLoaded
import SlispCompiler.Correctness.FullImageInternCompareSourceEvents
import SlispCompiler.Correctness.FullImageNativeSourceTailCpuSteps
import SlispCompiler.Correctness.FullImageInternCandidateBytes
import SlispCompiler.Correctness.FullImageInternSearchResources
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 2000000
/- Actual candidate count/candidate moves retain the saved-frontier resource
contract and the natural prefetch queue. Aided by Muse Spark and Codex. -/
theorem fullCompile_intern_candidate_dispatch_source_events
    (world : SectorLisp.X86.BiosWorld)
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target scratch limit reserve : Nat}
    {frontier keyboardCursor : Word} {token : List Byte}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageInternSearchResources image semantic before.bus.machine.arch frontier limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (found : lookupLabel image.labels 30=.ok target)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+8))
    (tokenRep : SectorLisp.X86.ScratchTokenRep before.bus.machine.arch scratch token)
    (queue : before.bus.machine.prefetch.bytes=(if target%2=0 then [] else [0x74]))
    (cursor : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+8+(if target%2=0 then 0 else 1)))
    (platform : environment.platform=OperandBus.ramPlatform)
    (ready : FullImageNativeEventReady before before) :
    ∃ (next : Nat) (middle final : InputControl.State Memory) (branchEvent : RunControl.Event) (jumpEvents : List RunControl.Event),
      lookupLabel image.labels 32=.ok next ∧
      middle=fullImageNativeBranchReturned .equal (decide (target%2≠0)) profiles (target+8) before ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) ([branchEvent]++jumpEvents) (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 2 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=(if before.bus.machine.arch.flags.zero then BitVec.ofNat 16 next else BitVec.ofNat 16 (target+16)) ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧ final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧ final.bus.machine.arch.flags=before.bus.machine.arch.flags ∧
      FullImageInternSearchResources image semantic final.bus.machine.arch frontier limit reserve ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨middle,branchEvent,branchState,branchRun,branchCpu,branchCore,branchBios,branchArch,branchIp,regs,memory,segments,flags,
    resources,tokenMid,words,midQueue,midCursor,midReady,midKeyboard⟩ :=
    fullCompile_intern_candidate_branch_source_events world profiles haltProfile waitProfile compiled pre keyboard found entry tokenRep queue cursor platform ready
  obtain ⟨next,nextFound,bound,skip,append⟩ := fullCompile_intern_candidate_jumps_loaded (st:=middle.bus.machine.arch) compiled resources.projection.nativeCode found
  let site := target+(if before.bus.machine.arch.flags.zero then 13 else 10)
  let dest := if before.bus.machine.arch.flags.zero then next else target+16
  let queued : Bool := decide (target%2≠0) && !before.bus.machine.arch.flags.zero
  have loaded : NativeGcRelativeJumpLoaded image middle.bus.machine.arch site dest := by
    cases z : before.bus.machine.arch.flags.zero
    · simpa [site,dest,z] using skip
    · simpa [site,dest,z] using append
  have jumpBound : site+3≤65536 := by dsimp [site];split <;> omega
  have jumpEntry : middle.bus.machine.arch.ip=BitVec.ofNat 16 site := by
    cases z : before.bus.machine.arch.flags.zero <;> simpa [site,z] using branchIp
  have jumpQueue : middle.bus.machine.prefetch.bytes=if queued then [0xe9] else [] := by
    cases z : before.bus.machine.arch.flags.zero <;> by_cases even : target%2=0 <;> simpa [queued,z,even] using midQueue
  have jumpCursor : middle.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if queued then 1 else 0)) := by
    cases z : before.bus.machine.arch.flags.zero <;> by_cases even : target%2=0 <;> simpa [queued,site,z,even] using midCursor
  have oddQueued : queued=true → site%2=1 := by
    intro selected
    have parts : decide (target%2≠0)=true ∧ !before.bus.machine.arch.flags.zero=true := by simpa [queued] using selected
    have odd : target%2≠0 := of_decide_eq_true parts.1
    have z : before.bus.machine.arch.flags.zero=false := by simpa using parts.2
    have sameSite : site=target+10 := by simp [site,z]
    have parity : (target+10)%2=target%2 := by omega
    rw [sameSite,parity]
    omega
  obtain ⟨final,jumpEvents,jumpRun,jumpCpu,jumpCore,jumpBios,jumpIp,frame,finalResources,tokenPost,jumpQuiet,finalKeyboard⟩ :=
    fullImage_intern_jump_search_resources queued world profiles haltProfile waitProfile compiled resources midKeyboard tokenMid loaded
      jumpBound jumpEntry jumpQueue jumpCursor oddQueued platform (show FullImageNativeEventReady middle middle from {midReady with inputs:=rfl})
  have bios := SectorLisp.X86.bios_execution_append branchBios jumpBios
  simp only [List.nil_append] at bios
  have postIp : final.bus.machine.arch.ip=(if before.bus.machine.arch.flags.zero then BitVec.ofNat 16 next else BitVec.ofNat 16 (target+16)) := by
    cases z : before.bus.machine.arch.flags.zero <;> simpa [dest,z] using jumpIp
  have finalReady := midReady.trans jumpQuiet.toNativeReady
  have quiet := finalReady.fresh jumpQuiet.queue jumpQuiet.cursor
  have postWords (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset :=
    (frame.stackWord offset).trans (words offset)
  exact ⟨next,middle,final,branchEvent,jumpEvents,nextFound,branchState,RunControl.steps_trans (.next branchRun (.refl _)) jumpRun,
    .succ branchCpu jumpCpu,.succ branchCore jumpCore,bios,postIp,frame.regs.trans regs,frame.memory.trans memory,
    frame.segments.trans segments,frame.flags.trans flags,finalResources,tokenPost,postWords,quiet,finalKeyboard⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_intern_candidate_dispatch_source_events
