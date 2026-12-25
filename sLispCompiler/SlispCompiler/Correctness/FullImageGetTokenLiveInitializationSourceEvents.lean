/- Real raw182 CALL/patch/live guard/MOV initialization, independent of the
   original-data snapshot and DX role. Aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageRead182LiveSourceKeyboardCallEvents
import SlispCompiler.Correctness.FullImageRead86LiveSourceKeyboardPatchEvents
import SlispCompiler.Correctness.FullImageRead9LiveGuard3SourceKeyboardEvents
import SlispCompiler.Correctness.FullImageRead9LiveSourceKeyboardInitialization
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 8000000
set_option maxRecDepth 262144

theorem fullCompile_getToken_live_initialization_source_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {keyboardCursor : Word}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (covered : 14≤reserve) (entry : before.bus.machine.arch.ip=182)
    (stackSafe : (SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffc).toNat+2≤(before.bus.machine.arch.regs .sp).toNat)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ (target : Nat) (final : InputControl.State Memory) (events : List RunControl.Event),
      lookupLabel image.labels 9=.ok target ∧ lookupLabel image.labels 20=.ok (target+14) ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 6 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 6 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit (reserve-2) ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (target+14) ∧
      final.bus.machine.arch.regs .di=SectorLisp.X86.encodeCell semantic.eval.data.next ∧
      SectorLisp.X86.TokenPrefixRep final.bus.machine.arch (32768+4*semantic.eval.data.next) [] ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 ∧
      SectorLisp.X86.readByteReg final.bus.machine.arch .dl=SectorLisp.X86.readByteReg before.bus.machine.arch .dl ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=185 ∧
      FullImageKeyboardMemoryFrame before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffe=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffc=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffc ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.prefetch.bytes=(if (target+12)%2=0 then [] else [0x88]) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+14+(if (target+12)%2=0 then 0 else 1)) ∧
      FullImageNativeEventReady before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨called,callEvents,callRun,_,_,callBios,_,calledIp,calledSp,saved,calledRegs,calledDl,calledPre,callFrame,_,callBoundary,
    callWords,calledQuiet,calledStub,calledKeyboard⟩ :=
    fullCompile_read182_live_source_keyboard_call_events world profiles haltProfile waitProfile compiled pre
      (childReserve:=reserve-2) (by omega) keyboard.stub keyboard entry platform quiet
  obtain ⟨target,patched,patchEvents,found,patchRun,_,_,patchBios,patchedPre,patchedIp,patchedQuiet,patchFrame,patchedStub,patchedKeyboard⟩ :=
    fullCompile_read86_live_source_keyboard_patch_events world profiles haltProfile waitProfile compiled calledPre calledStub calledKeyboard
      calledIp platform {calledQuiet with inputs:=rfl}
  have lower : 2≤(before.bus.machine.arch.regs .sp).toNat := by have h := pre.room.lower;omega
  have calledNat : (before.bus.machine.arch.regs .sp-2).toNat=(before.bus.machine.arch.regs .sp).toNat-2 :=
    SectorLisp.X86.word_decrement_toNat _ 2 lower
  have patchedSp : patched.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 :=
    (congrFun patchFrame.regs .sp).trans calledSp
  have patchedBoundary : SectorLisp.X86.loadWord patched.bus.machine.arch .ds 0xfffc=
      SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffc := by
    unfold SectorLisp.X86.loadWord
    rw [patchFrame.memory,patchFrame.segments]
    exact callBoundary
  have guardSafe : (SectorLisp.X86.loadWord patched.bus.machine.arch .ds 0xfffc).toNat≤(patched.bus.machine.arch.regs .sp).toNat := by
    rw [patchedBoundary,patchedSp,calledNat];omega
  obtain ⟨guarded,guardEvents,guardRun,_,_,guardBios,guardPre,guardIp,guardRegs,guardSegments,guardMemory,_,guardQuiet,guardStub,guardKeyboard⟩ :=
    fullCompile_read9_live_guard3_source_keyboard_events world profiles haltProfile waitProfile compiled patchedPre patchedStub patchedKeyboard
      guardSafe found patchedIp platform {patchedQuiet with inputs:=rfl}
  obtain ⟨final,initEvent,lookFound,initRun,_,_,initBios,_,finalIp,di,token,initSp,initDl,finalPre,memory,segments,_,queue,cursor,
    finalReady,finalStub,finalKeyboard⟩ :=
    fullCompile_read9_live_source_keyboard_initialization world profiles haltProfile waitProfile compiled guardPre guardKeyboard guardStub
      found guardIp platform {guardQuiet with inputs:=rfl}
  have finalMemory : final.bus.machine.arch.memory=called.bus.machine.arch.memory :=
    memory.trans (guardMemory.trans patchFrame.memory)
  have finalSegments : final.bus.machine.arch.segments=called.bus.machine.arch.segments :=
    segments.trans (guardSegments.trans patchFrame.segments)
  have finalSp : final.bus.machine.arch.regs .sp=called.bus.machine.arch.regs .sp :=
    initSp.trans ((congrFun guardRegs .sp).trans (congrFun patchFrame.regs .sp))
  have frame := callFrame.source_readonly finalMemory finalSegments
  have finalSaved : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=185 := by
    rw [finalSp]
    unfold SectorLisp.X86.loadWord
    rw [finalMemory,finalSegments]
    exact saved
  have pending : SectorLisp.X86.readByteReg final.bus.machine.arch .dl=SectorLisp.X86.readByteReg before.bus.machine.arch .dl := by
    rw [initDl]
    unfold SectorLisp.X86.readByteReg
    rw [guardRegs,patchFrame.regs]
    exact calledDl
  have words (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bounded : offset.toNat+1<32768) :
      SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    unfold SectorLisp.X86.loadWord
    rw [finalMemory,finalSegments]
    exact callWords offset above bounded
  have bios := SectorLisp.X86.bios_execution_append
    (SectorLisp.X86.bios_execution_append (SectorLisp.X86.bios_execution_append callBios patchBios) guardBios) initBios
  simp only [List.nil_append] at bios
  exact ⟨target,final,((callEvents++patchEvents)++guardEvents)++[initEvent],found,lookFound,
    RunControl.steps_trans (RunControl.steps_trans (RunControl.steps_trans callRun patchRun) guardRun) (.next initRun (.refl _)),
    SectorLisp.X86.bios_execution_steps bios,bios,finalPre,finalIp,di,token,finalSp.trans calledSp,pending,finalSaved,
    frame,frame.buffer_word pre,frame.stack_boundary_word pre,words,queue,cursor,
    ((calledQuiet.toNativeReady.trans patchedQuiet.toNativeReady).trans guardQuiet.toNativeReady).trans finalReady,finalStub,finalKeyboard⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_getToken_live_initialization_source_events
