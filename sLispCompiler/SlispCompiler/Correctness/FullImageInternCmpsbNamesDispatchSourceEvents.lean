import SlispCompiler.Correctness.FullImageInternCmpsbNames
import SlispCompiler.Correctness.FullImageInternCmpsbDispatchSourceEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 2000000
/- Represented names determine the actual CMPSB/JE/E9 source trace.
Aided by Muse Spark and Codex. -/
theorem fullCompile_intern_cmpsb_names_dispatch_source_events
    (world : SectorLisp.X86.BiosWorld)
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target scratch limit reserve : Nat}
    {frontier keyboardCursor : Word} {token : List Byte}
    {candidate : Nat} {candidateName : List Byte}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageInternSearchResources image semantic before.bus.machine.arch frontier limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (found : lookupLabel image.labels 30=.ok target)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+16))
    (tokenRep : SectorLisp.X86.ScratchTokenRep before.bus.machine.arch scratch token)
    (queue : before.bus.machine.prefetch.bytes=[])
    (cursor : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+16))
    (nameRep : SectorLisp.X86.SymbolName before.bus.machine.arch candidate candidateName)
    (source : before.bus.machine.arch.regs .si=BitVec.ofNat 16 scratch)
    (destination : before.bus.machine.arch.regs .di=BitVec.ofNat 16 candidate)
    (es : before.bus.machine.arch.segments .es=before.bus.machine.arch.segments .ds)
    (countBound : token.length+1<65536)
    (counter : before.bus.machine.arch.regs .cx=BitVec.ofNat 16 (token.length+1))
    (platform : environment.platform=OperandBus.ramPlatform)
    (ready : FullImageNativeEventReady before before) :
    ∃ (next : Nat) (compared branched final : InputControl.State Memory)
      (compareEvents : List RunControl.Event) (branchEvent : RunControl.Event) (jumpEvents : List RunControl.Event) (consumed : Nat),
      lookupLabel image.labels 33=.ok next ∧
      compared.bus.machine.arch=SectorLisp.X86.RuntimeCore.execute false (.base (.base .repeCmpsb)) 2 before.bus.machine.arch ∧
      branched=fullImageNativeBranchReturned .equal (decide (target%2≠0)) profiles (target+18) compared ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before)
        (compareEvents++([branchEvent]++jumpEvents)) (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 3 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=(if token=candidateName then BitVec.ofNat 16 next else BitVec.ofNat 16 (target+26)) ∧
      0<consumed ∧ consumed≤token.length+1 ∧
      final.bus.machine.arch.regs .cx=BitVec.ofNat 16 (token.length+1-consumed) ∧
      final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .si+BitVec.ofNat 16 consumed ∧
      final.bus.machine.arch.regs .di=before.bus.machine.arch.regs .di+BitVec.ofNat 16 consumed ∧
      final.bus.machine.arch.flags.zero=decide (token=candidateName) ∧
      (token=candidateName → consumed=token.length+1) ∧
      (token≠candidateName → consumed≤candidateName.length+1) ∧
      (∀ reg : SectorLisp.X86.Reg,reg≠.si → reg≠.di → reg≠.cx → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      FullImageInternSearchResources image semantic final.bus.machine.arch frontier limit reserve ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨compared,compareEvents,compareRun,compareCpu,compareCore,compareBios,compareArch,compareIp,regs,memory,segments,direction,
    resources,tokenMid,words,midQueue,midCursor,midReady,midKeyboard⟩ :=
    fullCompile_intern_cmpsb_source_events world profiles haltProfile waitProfile compiled pre keyboard found entry tokenRep queue cursor platform ready
  obtain ⟨consumed,positive,consumedBound,cx,si,di,zero,matched,mismatched⟩ :=
    fullImage_intern_cmpsb_names_result tokenRep nameRep source destination es countBound counter pre.projection.direction compareArch
  have branchEntry : compared.bus.machine.arch.ip=BitVec.ofNat 16 (target+18) := by simpa [Nat.add_assoc] using compareIp
  have branchCursor : compared.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+18+(if target%2=0 then 0 else 1)) := by
    simpa [Nat.add_assoc] using midCursor
  obtain ⟨next,branched,final,branchEvent,jumpEvents,nextFound,branchState,dispatchRun,dispatchCpu,dispatchCore,dispatchBios,dispatchIp,
    postRegs,postMemory,postSegments,postFlags,postResources,postToken,postWords,postQuiet,postKeyboard⟩ :=
    fullCompile_intern_cmpsb_dispatch_source_events world profiles haltProfile waitProfile compiled resources midKeyboard found
      branchEntry tokenMid midQueue branchCursor platform (show FullImageNativeEventReady compared compared from {midReady with inputs:=rfl})
  have bios := SectorLisp.X86.bios_execution_append compareBios dispatchBios
  simp only [List.nil_append] at bios
  have ip : final.bus.machine.arch.ip=(if token=candidateName then BitVec.ofNat 16 next else BitVec.ofNat 16 (target+26)) := by
    simpa only [zero,decide_eq_true_eq] using dispatchIp
  have quiet := (midReady.trans postQuiet.toNativeReady).fresh postQuiet.queue postQuiet.cursor
  have finalWords (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset :=
    (postWords offset).trans (words offset)
  have finalRegs (reg : SectorLisp.X86.Reg) (notSi : reg≠.si) (notDi : reg≠.di) (notCx : reg≠.cx) : final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg :=
    (congrFun postRegs reg).trans (regs reg notSi notDi notCx)
  exact ⟨next,compared,branched,final,compareEvents,branchEvent,jumpEvents,consumed,nextFound,compareArch,branchState,
    RunControl.steps_trans compareRun dispatchRun,.succ compareCpu dispatchCpu,.succ compareCore dispatchCore,bios,ip,positive,consumedBound,
    (congrFun postRegs .cx).trans cx,(congrFun postRegs .si).trans si,(congrFun postRegs .di).trans di,
    (congrArg (fun f => f.zero) postFlags).trans zero,matched,mismatched,finalRegs,postMemory.trans memory,postSegments.trans segments,
    postResources,postToken,finalWords,quiet,postKeyboard⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_intern_cmpsb_names_dispatch_source_events
