import SlispCompiler.Correctness.FullImageInternCompareSourceEvents
import SlispCompiler.Correctness.FullImageInternCandidateDispatchSourceEvents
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
theorem fullCompile_intern_compare_dispatch_source_events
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
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+6))
    (tokenRep : SectorLisp.X86.ScratchTokenRep before.bus.machine.arch scratch token)
    (queue : before.bus.machine.prefetch.bytes=(if target%2=0 then [] else [0x38]))
    (cursor : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+6+(if target%2=0 then 0 else 1)))
    (platform : environment.platform=OperandBus.ramPlatform)
    (ready : FullImageNativeEventReady before before) :
    ∃ (next : Nat) (compared branched final : InputControl.State Memory) (compareEvent branchEvent : RunControl.Event) (jumpEvents : List RunControl.Event),
      lookupLabel image.labels 32=.ok next ∧
      branched=fullImageNativeBranchReturned .equal (decide (target%2≠0)) profiles (target+8) compared ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before)
        ([compareEvent]++([branchEvent]++jumpEvents)) (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 3 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=(if before.bus.machine.arch.memory
        (SectorLisp.X86.physical (before.bus.machine.arch.segments .ds) (before.bus.machine.arch.regs .di))=0
        then BitVec.ofNat 16 next else BitVec.ofNat 16 (target+16)) ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧ final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧ final.bus.machine.arch.flags=compared.bus.machine.arch.flags ∧
      FullImageInternSearchResources image semantic final.bus.machine.arch frontier limit reserve ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨compared,compareEvent,_,compareRun,compareCpu,compareCore,compareBios,compareArch,compareIp,regs,memory,segments,direction,zero,
    resources,tokenMid,words,midQueue,midCursor,midReady,midKeyboard⟩ :=
    fullCompile_intern_compare_source_events world profiles haltProfile waitProfile compiled pre keyboard found entry tokenRep queue cursor platform ready
  have branchEntry : compared.bus.machine.arch.ip=BitVec.ofNat 16 (target+8) := by simpa [Nat.add_assoc] using compareIp
  have branchCursor : compared.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+8+(if target%2=0 then 0 else 1)) := by
    simpa [Nat.add_assoc] using midCursor
  obtain ⟨next,branched,final,branchEvent,jumpEvents,nextFound,branchState,dispatchRun,dispatchCpu,dispatchCore,dispatchBios,dispatchIp,
    postRegs,postMemory,postSegments,postFlags,postResources,postToken,postWords,postQuiet,postKeyboard⟩ :=
    fullCompile_intern_candidate_dispatch_source_events world profiles haltProfile waitProfile compiled resources midKeyboard found
      branchEntry tokenMid midQueue branchCursor platform (show FullImageNativeEventReady compared compared from {midReady with inputs:=rfl})
  have bios := SectorLisp.X86.bios_execution_append compareBios dispatchBios
  simp only [List.nil_append] at bios
  have ip : final.bus.machine.arch.ip=(if before.bus.machine.arch.memory
      (SectorLisp.X86.physical (before.bus.machine.arch.segments .ds) (before.bus.machine.arch.regs .di))=0
      then BitVec.ofNat 16 next else BitVec.ofNat 16 (target+16)) := by
    by_cases nul : before.bus.machine.arch.memory
        (SectorLisp.X86.physical (before.bus.machine.arch.segments .ds) (before.bus.machine.arch.regs .di))=0
    · have z := zero.mpr nul;simpa only [z,nul,ite_true] using dispatchIp
    · have z : compared.bus.machine.arch.flags.zero=false := by
        cases value : compared.bus.machine.arch.flags.zero with
        | false => rfl
        | true => exact False.elim (nul (zero.mp value))
      simpa only [z,Bool.false_eq_true,nul,ite_false] using dispatchIp
  have quiet := (midReady.trans postQuiet.toNativeReady).fresh postQuiet.queue postQuiet.cursor
  have finalWords (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset :=
    (postWords offset).trans (words offset)
  exact ⟨next,compared,branched,final,compareEvent,branchEvent,jumpEvents,nextFound,branchState,RunControl.steps_trans (.next compareRun (.refl _)) dispatchRun,
    .succ compareCpu dispatchCpu,.succ compareCore dispatchCore,bios,ip,postRegs.trans regs,postMemory.trans memory,postSegments.trans segments,
    postFlags,postResources,postToken,finalWords,quiet,postKeyboard⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_intern_compare_dispatch_source_events
