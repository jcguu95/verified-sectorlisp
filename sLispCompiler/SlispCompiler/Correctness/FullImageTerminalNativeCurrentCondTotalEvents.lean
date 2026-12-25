import SlispCompiler.Correctness.FullImageTerminalNativeSourceCondEvents
import SlispCompiler.Correctness.FullImageTerminalLabel5CondSourceEvents
import SlispCompiler.Correctness.FullImageTerminalEvconInterface
import SlispCompiler.Correctness.FullImageNativeSourceCondChildResourceMovingKeyboardBiosEvents
import SlispCompiler.Correctness.FullImageLabel5CondChildResourceSourceMovingKeyboardBiosEvents
import SlispCompiler.Correctness.FullImageNativeSourceCurrentGuardRejectKeyboardBiosEvents
import SlispCompiler.Correctness.FullCompileInitialPointerBounds
/- Moving-cursor adaptation: the actual Evcon child cursor is propagated
   through every original silent dispatch/guard prefix. Original source
   reserves, caller and firmware returns are unchanged.
   Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
/- All actual original CAR/CDR guard outcomes for current COND construct the
same source/firmware return using only its specific Evcon child duty.
Aided by Muse Spark and Codex. -/
theorem fullCompile_native_current_cond_total_child_resource_source_moving_keyboard_bios_events_terminal
    (worldBefore worldAfter : SectorLisp.X86.BiosWorld)
    (auxiliary : Bool) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic output : AssemblyConcrete.RuntimeEvalState} {observations : List SectorLisp.X86.BiosEvent}
    {policy : AssemblyConcrete.StackPolicy}
    {keyboardCursor : SectorLisp.X86.Word}
    {before : InputControl.State Memory} {node site limit spareReserve sourceReserve : Nat}
    {originalHead originalTail localEnvironment clauses result : Ptr} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (original : image.initialHeap.toList[node]?=some (originalHead,originalTail))
    (source : SectorLisp.X86.RuntimeEvconResourceBudget policy limit semantic clauses localEnvironment output result observations sourceReserve)
    (observed : SectorLisp.X86.observeBiosEvents worldBefore observations=some worldAfter)
    (invariant : SectorLisp.X86.RuntimeRecursiveInvariant semantic)
    (child : FullImageEvconLocalResourceMovingTerminalKeyboardBiosGoal image limit environment profiles haltProfile waitProfile
      semantic output clauses localEnvironment result observations sourceReserve worldBefore worldAfter)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit (15904+sourceReserve+spareReserve) localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch worldBefore keyboardCursor)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (found : lookupLabel image.labels (1000+node)=.ok site)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site)
    (cell : AssemblyLisp.fetch semantic.eval (.cell node)=some (.atom 18,clauses))
    (word : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.cell node))
    (platform : environment.platform=OperandBus.ramPlatform)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final count events finalCursor,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps count before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution count before.bus.machine.arch final.bus.machine.arch worldBefore worldAfter observations ∧
      SectorLisp.X86.observeBiosEvents worldBefore observations=some worldAfter ∧
      AssemblyConcrete.Eval SectorLisp.X86.readerMachineContext ⟨0,2⟩ semantic (.cell node) localEnvironment output result observations ∧
      FullImageEvalSourceTerminalFirmwareReturn image output before final limit (15904+sourceReserve+spareReserve) localEnvironment result ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch worldAfter finalCursor := by
  cases passed : (((SectorLisp.X86.encodePtr (.atom 18)-BitVec.ofNat 16 (pointerWord originalHead))==0) &&
      ((SectorLisp.X86.encodePtr clauses-BitVec.ofNat 16 (pointerWord originalTail))==0))
  · obtain ⟨label5,middle,headEvents,labelFound,headRun,headCpu,headCore,headBios,middleIP,middleAX,middleSP,middleSI,
      middleCommon,middleData,middleBoundary,headWords,headQuiet,middleStub,middleKeyboard⟩ :=
      fullCompile_native_source_current_guard_reject_keyboard_bios_events worldBefore profiles haltProfile waitProfile compiled nodeBound original
        pre stub keyboard data (by omega) found entry cell word passed platform quiet
    obtain ⟨final,tailCount,tailEvents,finalCursor,tailRun,tailCore,tailBios,tailObserved,meaning,post,loaded,finalKeyboard⟩ :=
      fullCompile_label5_cond_child_resource_source_moving_keyboard_bios_events_terminal worldBefore worldAfter auxiliary profiles haltProfile waitProfile
        compiled source observed invariant child middleCommon middleStub middleKeyboard middleData labelFound middleIP
        cell middleAX
        (Nat.lt_trans nodeBound (fullCompile_initial_heap_word_capacity compiled)) platform {headQuiet with inputs:=rfl}
    have caller : final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by
      rw [post.returnIP,middleSP];exact headWords _ (Nat.le_refl _) pre.room.upper
    have stack : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 := by rw [post.returnSP,middleSP]
    exact ⟨final,_,_,finalCursor,RunControl.steps_trans headRun tailRun,fullImageGcArchitectureCore_steps_trans headCore tailCore,
      by simpa using SectorLisp.X86.bios_execution_append headBios tailBios,tailObserved,meaning,
      ⟨⟨post.resultWord,post.resultBound,caller,stack,post.common,post.data,
        fun offset above bounded => (post.callerWords offset (by rw [middleSP];exact above) bounded).trans (headWords offset above bounded),
        {post.quiet with inputs:=post.quiet.inputs.trans headQuiet.inputs}⟩,post.firmware⟩,loaded,finalKeyboard⟩
  · have fields := Bool.and_eq_true_iff.mp passed
    have carWord := (nativeSource_word_sub_zero _ _).mp fields.1
    have cdrWord := (nativeSource_word_sub_zero _ _).mp fields.2
    have headEq := fullCompile_original_head_word_equal_cond compiled original carWord
    subst originalHead
    obtain ⟨reject,final,clauseCount,events,finalCursor,rejectFound,run,core,bios,observed,meaning,post,loaded,finalKeyboard⟩ :=
      fullCompile_native_source_cond_child_resource_moving_keyboard_return_bios_events_terminal worldBefore worldAfter auxiliary profiles haltProfile waitProfile
        compiled nodeBound original source observed invariant child pre stub keyboard data found entry cell cdrWord word platform quiet
    exact ⟨final,_,events,finalCursor,run,core,bios,observed,meaning,post,loaded,finalKeyboard⟩
end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_native_current_cond_total_child_resource_source_moving_keyboard_bios_events_terminal
