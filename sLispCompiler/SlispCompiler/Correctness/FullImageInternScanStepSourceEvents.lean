import SlispCompiler.Correctness.FullImageInternScasSourceEvents
import SlispCompiler.Correctness.FullImageInternScanDispatchSourceEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 2000000
/- Actual RAM SCASB and relocated JNE/E9 determine source scan progress.
Aided by Muse Spark and Codex. -/
theorem fullCompile_intern_scan_step_source_events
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
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+29))
    (tokenRep : SectorLisp.X86.ScratchTokenRep before.bus.machine.arch scratch token)
    (queue : before.bus.machine.prefetch.bytes=(if target%2=0 then [0xae] else []))
    (cursor : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+29+(if target%2=0 then 1 else 0)))
    (accumulator : before.bus.machine.arch.regs .ax=0)
    (platform : environment.platform=OperandBus.ramPlatform)
    (ready : FullImageNativeEventReady before before) :
    ∃ (next : Nat) (scanned branched final : InputControl.State Memory) (scanEvent branchEvent : RunControl.Event) (jumpEvents : List RunControl.Event),
      lookupLabel image.labels 31=.ok next ∧ next=target+29 ∧
      scanned.bus.machine.arch=fullImageInternScasArch before.bus.machine.arch ∧
      branched=fullImageNativeScanBranchReturned .notEqual (decide (target%2≠0)) profiles (target+30) scanned ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) ([scanEvent]++([branchEvent]++jumpEvents)) (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 3 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=(if before.bus.machine.arch.memory
        (SectorLisp.X86.physical (before.bus.machine.arch.segments .es) (before.bus.machine.arch.regs .di))=0
        then BitVec.ofNat 16 (target+38) else BitVec.ofNat 16 (target+29)) ∧
      final.bus.machine.arch.regs .di=before.bus.machine.arch.regs .di+1 ∧
      (∀ reg : SectorLisp.X86.Reg,reg≠.di → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧ final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      FullImageInternSearchResources image semantic final.bus.machine.arch frontier limit reserve ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨scanned,scanEvent,_,scanRun,scanCpu,scanCore,scanBios,scanArch,scanIp,di,regs,zero,memory,segments,
    resources,tokenMid,words,midQueue,midCursor,midReady,midKeyboard⟩ :=
    fullCompile_intern_scas_source_events world profiles haltProfile waitProfile compiled pre keyboard found entry tokenRep queue cursor accumulator platform ready
  have branchEntry : scanned.bus.machine.arch.ip=BitVec.ofNat 16 (target+30) := scanIp
  obtain ⟨next,branched,final,branchEvent,jumpEvents,nextFound,branchState,dispatchRun,dispatchCpu,dispatchCore,dispatchBios,dispatchIp,
    postRegs,postMemory,postSegments,_,postResources,postToken,postWords,postQuiet,postKeyboard⟩ :=
    fullCompile_intern_scan_dispatch_source_events world profiles haltProfile waitProfile compiled resources midKeyboard found branchEntry tokenMid midQueue midCursor
      platform (show FullImageNativeEventReady scanned scanned from {midReady with inputs:=rfl})
  obtain ⟨actual,actualFound,found31,_,_,_,_⟩ := fullCompile_nativeInternSkipCode compiled
  have same : actual=target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have nextEq : next=target+29 := by rw [found31] at nextFound;exact (Except.ok.inj nextFound).symm
  have bios := SectorLisp.X86.bios_execution_append scanBios dispatchBios
  simp only [List.nil_append] at bios
  have ip : final.bus.machine.arch.ip=(if before.bus.machine.arch.memory
        (SectorLisp.X86.physical (before.bus.machine.arch.segments .es) (before.bus.machine.arch.regs .di))=0
        then BitVec.ofNat 16 (target+38) else BitVec.ofNat 16 (target+29)) := by
    by_cases nul : before.bus.machine.arch.memory
      (SectorLisp.X86.physical (before.bus.machine.arch.segments .es) (before.bus.machine.arch.regs .di))=0
    · have z := zero.mpr nul;simpa only [z,nul,Bool.not_true,Bool.false_eq_true,ite_true,ite_false] using dispatchIp
    · have z : scanned.bus.machine.arch.flags.zero=false := by
        cases value : scanned.bus.machine.arch.flags.zero with
        | false => rfl
        | true => exact False.elim (nul (zero.mp value))
      simpa only [z,nul,Bool.not_false,ite_true,ite_false,nextEq] using dispatchIp
  have quiet := (midReady.trans postQuiet.toNativeReady).fresh postQuiet.queue postQuiet.cursor
  have finalWords (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset :=
    (postWords offset).trans (words offset)
  have finalRegs (reg : SectorLisp.X86.Reg) (notDi : reg≠.di) : final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg :=
    (congrFun postRegs reg).trans (regs reg notDi)
  exact ⟨next,scanned,branched,final,scanEvent,branchEvent,jumpEvents,nextFound,nextEq,scanArch,branchState,
    RunControl.steps_trans (.next scanRun (.refl _)) dispatchRun,.succ scanCpu dispatchCpu,.succ scanCore dispatchCore,bios,ip,
    (congrFun postRegs .di).trans di,finalRegs,postMemory.trans memory,postSegments.trans segments,postResources,postToken,finalWords,quiet,postKeyboard⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_intern_scan_step_source_events
