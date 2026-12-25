import SlispCompiler.Correctness.FullImageTerminalNativeCurrentCondTotalEvents
import SlispCompiler.Correctness.FullImageTerminalEvconInterface
import SlispCompiler.Correctness.FullImageNativeCurrentCondTotalChildResourceSourceMovingKeyboardBiosEvents
import SlispCompiler.Correctness.FullImageEvalIngressLiveBiosEvents
import SlispCompiler.Correctness.FullImageCompileDispatchLiveBiosEvents
import SlispCompiler.Correctness.FullImageNativeDispatchSourceComplete
/- Moving-cursor adaptation: the actual Evcon child cursor is propagated
   through every original silent dispatch/guard prefix. Original source
   reserves, caller and firmware returns are unchanged.
   Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
/- Both original COND ingresses and every actual guard outcome, under the
specific Evcon source child duty. Aided by Muse Spark and Codex. -/
theorem fullCompile_eval_ingress_original_current_cond_child_resource_source_moving_keyboard_bios_events_terminal
    (ingress : FullImageEvalIngress) (worldBefore worldAfter : SectorLisp.X86.BiosWorld)
    (auxiliary : Bool) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic output : AssemblyConcrete.RuntimeEvalState} {observations : List SectorLisp.X86.BiosEvent}
    {policy : AssemblyConcrete.StackPolicy}
    {keyboardCursor : SectorLisp.X86.Word}
    {before : InputControl.State Memory} {limit spareReserve sourceReserve address : Nat}
    {localEnvironment clauses result : Ptr} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (source : SectorLisp.X86.RuntimeEvconResourceBudget policy limit semantic clauses localEnvironment output result observations sourceReserve)
    (observed : SectorLisp.X86.observeBiosEvents worldBefore observations=some worldAfter)
    (invariant : SectorLisp.X86.RuntimeRecursiveInvariant semantic)
    (child : FullImageEvconLocalResourceMovingTerminalKeyboardBiosGoal image limit environment profiles haltProfile waitProfile
      semantic output clauses localEnvironment result observations sourceReserve worldBefore worldAfter)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit (15904+sourceReserve+spareReserve) localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch worldBefore keyboardCursor)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (ingress.offset image))
    (cell : AssemblyLisp.fetch semantic.eval (.cell address)=some (.atom 18,clauses))
    (expressionWord : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.cell address))
    (nodeBound : address<image.initialHeap.size)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final count events finalCursor,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps count before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution count before.bus.machine.arch final.bus.machine.arch worldBefore worldAfter observations ∧
      AssemblyConcrete.Eval SectorLisp.X86.readerMachineContext ⟨0,2⟩ semantic (.cell address) localEnvironment output result observations ∧
      FullImageEvalSourceTerminalFirmwareReturn image output before final limit (15904+sourceReserve+spareReserve) localEnvironment result ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch worldAfter finalCursor := by
  have nativeReserve : 15904≤15904+sourceReserve+spareReserve := by omega
  have boundary := fullCompile_initial_stack_boundary compiled data pre.dataSegment
  obtain ⟨start,dispatchBefore,headEvents,found,headRun,headCore,headBios,headCommon,headIP,headRegs,headSegments,headMemory,headWords,headQuiet⟩ :=
    fullCompile_eval_ingress_guard_live_bios_events ingress worldBefore profiles haltProfile waitProfile compiled pre boundary entry nativeReserve platform quiet
  have dispatchWord : dispatchBefore.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.cell address) :=
    (congrFun headRegs .ax).trans expressionWord
  obtain ⟨middle,dispatchCount,dispatchEvents,dispatchRun,dispatchCore,dispatchBios,dispatchObserved,selected,common,regs,segments,memory,words,dispatchQuiet⟩ :=
    fullCompile_native_dispatch_live_bios_events worldBefore profiles haltProfile waitProfile compiled headCommon found headIP headQuiet.queue
      (headQuiet.cursor.trans headIP) platform {headQuiet.toNativeReady with inputs:=rfl}
  have search := fullCompile_native_word_search_source_complete compiled
    (Nat.le_of_lt (fullCompile_initial_heap_word_capacity compiled)) nodeBound
  rw [dispatchWord] at selected
  change FullImageNativeDispatchResult image (fullImageNativeWordSearch (image.initialHeap.size+1)
    (List.range image.initialHeap.size) (BitVec.ofNat 16 (32768+4*address))) middle.bus.machine.arch at selected
  rw [search] at selected
  obtain ⟨site,originalCell,siteFound,selectedOriginal,middleIP⟩ := selected
  rcases originalCell with ⟨originalHead,tail⟩
  have selectedSource : image.initialHeap.toList[address]?=some (originalHead,tail) := by simpa [imageHeap] using selectedOriginal
  have middleWord : middle.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.cell address) := (congrFun regs .ax).trans dispatchWord
  have middleSP : middle.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp :=
    (congrFun regs .sp).trans (congrFun headRegs .sp)
  have middleData := (data.readonly headMemory).readonly memory
  have middleStub : FullImageTeletypeStubLoaded middle.bus.machine.arch :=
    (stub.memory_frame headMemory).memory_frame memory
  have middleKeyboard := (keyboard.memory_frame headMemory).memory_frame memory
  obtain ⟨final,tailCount,tailEvents,finalCursor,tailRun,tailCore,tailBios,tailObserved,meaning,post,loaded,finalKeyboard⟩ :=
    fullCompile_native_current_cond_total_child_resource_source_moving_keyboard_bios_events_terminal worldBefore worldAfter auxiliary profiles haltProfile waitProfile
      compiled nodeBound selectedSource source observed invariant child common middleStub middleKeyboard middleData siteFound middleIP cell middleWord platform {dispatchQuiet with inputs:=rfl}
  have returnIP : final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by
    rw [post.returnIP,middleSP];exact (words _).trans (headWords _)
  have returnSP : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 := by rw [post.returnSP,middleSP]
  have callers (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bounded : offset.toNat+1<32768) :=
    ((post.callerWords offset (by rw [middleSP];exact above) bounded).trans (words offset)).trans (headWords offset)
  exact ⟨final,_,_,finalCursor,RunControl.steps_trans (RunControl.steps_trans headRun dispatchRun) tailRun,
    fullImageGcArchitectureCore_steps_trans (fullImageGcArchitectureCore_steps_trans headCore dispatchCore) tailCore,
    by simpa using SectorLisp.X86.bios_execution_append (SectorLisp.X86.bios_execution_append headBios dispatchBios) tailBios,meaning,
    ⟨⟨post.resultWord,post.resultBound,returnIP,returnSP,post.common,post.data,callers,
      {post.quiet with inputs:=post.quiet.inputs.trans (dispatchQuiet.inputs.trans headQuiet.inputs)}⟩,post.firmware⟩,loaded,finalKeyboard⟩
end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_eval_ingress_original_current_cond_child_resource_source_moving_keyboard_bios_events_terminal
