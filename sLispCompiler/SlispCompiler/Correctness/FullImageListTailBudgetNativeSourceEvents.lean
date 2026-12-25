import SlispCompiler.Correctness.FullImageListTailCallSourceEvents
import SlispCompiler.Correctness.FullImageReadContinuationLivePatchEvents
import SlispCompiler.Correctness.FullImageReaderGuard3LiveEvents
import SlispCompiler.Correctness.FullImageReadGuardBytes
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
private theorem list_tail_budget_setReg_self (st : SectorLisp.X86.State) (reg : SectorLisp.X86.Reg) :
    SectorLisp.X86.setReg st reg (st.regs reg)=st := by
  have same : (fun r => if r=reg then st.regs reg else st.regs r)=st.regs := by
    funext r;by_cases h : r=reg
    · rw [ite_eq_left h,h]
    · rw [ite_eq_right h]
  unfold SectorLisp.X86.setReg;rw [same]
/- Real tail298 PUSH/299 CALL/288 patch/native8 guard, no token or machine
   success premise. Source tailBudget is separate from retained machine
   childReserve. Aided by Muse Spark and Codex. -/
theorem fullCompile_list_tail_budget_native_source_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve childReserve tailBudget : Nat}
    {keyboardCursor : Word} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (covered : 4+childReserve≤reserve) (entry : before.bus.machine.arch.ip=298)
    (safe : (SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffc).toNat+4+tailBudget≤(before.bus.machine.arch.regs .sp).toNat)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ (target : Nat) (final : InputControl.State Memory) (events : List RunControl.Event),
      lookupLabel image.labels 8=.ok target ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 6 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 6 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (target+12) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-4 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=302 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp+2)=before.bus.machine.arch.regs .ax ∧
      (∀ reg : SectorLisp.X86.Reg,reg≠.sp → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit childReserve ∧
      (SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffc).toNat+tailBudget≤(final.bus.machine.arch.regs .sp).toNat ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffe=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffc=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffc ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨called,callEvents,callRun,callCore,callBios,callIp,callSp,callSaved,callHead,callRegs,callFlags,
    callPre,callKeyboard,callBuffer,callBoundary,callWords,callQuiet⟩ :=
    fullCompile_list_tail_call_source_events world profiles haltProfile waitProfile compiled pre keyboard covered entry platform quiet
  have callView : FullImageExecutionPre image semantic
      (SectorLisp.X86.setReg called.bus.machine.arch .bp (called.bus.machine.arch.regs .bp)) limit childReserve := by
    rw [list_tail_budget_setReg_self];exact callPre
  obtain ⟨target,native,patchEvent,found,patchRun,patchCpu,patchCore,patchBios,patchArch,nativeIp,patchRegs,patchMemory,
    patchSegments,patchFlags,patchPre,patchWords,patchQuiet,patchKeyboard⟩ :=
    fullCompile_read_continuation_live_patch_events true world profiles haltProfile waitProfile compiled callView callKeyboard
      callIp callQuiet.queue (by change called.bus.machine.prefetch.nextOffset=288;rw [callQuiet.cursor,callIp]) platform {callQuiet.toNativeReady with inputs:=rfl}
  change lookupLabel image.labels 8=.ok target at found
  have lower : 4≤(before.bus.machine.arch.regs .sp).toNat := by have := pre.room.lower;omega
  have nativeSafe : (SectorLisp.X86.loadWord native.bus.machine.arch .ds 0xfffc).toNat≤(native.bus.machine.arch.regs .sp).toNat := by
    simp only [SectorLisp.X86.loadWord,patchMemory,patchSegments,patchRegs]
    change (SectorLisp.X86.loadWord called.bus.machine.arch .ds 0xfffc).toNat≤(called.bus.machine.arch.regs .sp).toNat
    rw [callBoundary,callSp]
    change (SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffc).toNat≤(before.bus.machine.arch.regs .sp-BitVec.ofNat 16 4).toNat
    rw [SectorLisp.X86.word_decrement_toNat _ 4 lower];omega
  obtain ⟨actual,actualFound,base,whole⟩ := fullCompile_nativeReadGuardCode compiled
  have same : actual=target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  obtain ⟨final,guardEvents,guardRun,guardLength,guardCpu,guardCore,guardBios,guardPre,finalIp,guardRegs,
    guardSegments,guardMemory,guardWords,guardQuiet,guardKeyboard⟩ :=
    fullImage_reader_guard3_live_events world profiles haltProfile waitProfile compiled patchPre patchKeyboard
      ⟨base,whole⟩ nativeIp nativeSafe platform {patchQuiet with inputs:=rfl}
  have regs : final.bus.machine.arch.regs=called.bus.machine.arch.regs := guardRegs.trans patchRegs
  have memory : final.bus.machine.arch.memory=called.bus.machine.arch.memory := guardMemory.trans patchMemory
  have segments : final.bus.machine.arch.segments=called.bus.machine.arch.segments := guardSegments.trans patchSegments
  have finalPre : FullImageExecutionPre image semantic final.bus.machine.arch limit childReserve := by
    have bp := congrFun regs .bp;rw [←bp,list_tail_budget_setReg_self] at guardPre;exact guardPre
  have finalSp : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-4 := (congrFun regs .sp).trans callSp
  have boundary : SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffc=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffc := by
    unfold SectorLisp.X86.loadWord;rw [memory,segments];exact callBoundary
  have finalSafe : (SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffc).toNat+tailBudget≤(final.bus.machine.arch.regs .sp).toNat := by
    rw [boundary,finalSp];change (SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffc).toNat+tailBudget≤
      (before.bus.machine.arch.regs .sp-BitVec.ofNat 16 4).toNat
    rw [SectorLisp.X86.word_decrement_toNat _ 4 lower];omega
  have words (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bound : offset.toNat+1<32768) :=
    (guardWords offset).trans ((patchWords offset).trans (callWords offset above bound))
  have bios := SectorLisp.X86.bios_execution_append (SectorLisp.X86.bios_execution_append callBios patchBios) guardBios
  simp only [List.append_nil] at bios
  exact ⟨target,final,callEvents++patchEvent::guardEvents,found,
    RunControl.steps_trans callRun (.next patchRun guardRun),SectorLisp.X86.bios_execution_steps bios,bios,finalIp,finalSp,
    by rw [congrFun regs .sp];exact (guardWords _).trans ((patchWords _).trans callSaved),
    by rw [congrFun regs .sp];exact (guardWords _).trans ((patchWords _).trans callHead),
    fun reg different => (congrFun regs reg).trans (callRegs reg different),finalPre,finalSafe,guardKeyboard,
    by unfold SectorLisp.X86.loadWord;rw [memory,segments];exact callBuffer,boundary,words,
    {guardQuiet with inputs:=guardQuiet.inputs.trans (patchQuiet.inputs.trans callQuiet.inputs)}⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_list_tail_budget_native_source_events
