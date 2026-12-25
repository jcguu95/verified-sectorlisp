import SlispCompiler.Correctness.FullImageTerminalNativeCurrentApplicationTotalEvents
import SlispCompiler.Correctness.FullImageTerminalGcReturnResources
import SlispCompiler.Correctness.FullImageTerminalSourceReturn
import SlispCompiler.Correctness.FullImageTerminalEvalIngressInterface
import SlispCompiler.Correctness.FullImageNativeCurrentApplicationTotalChildResourceSourceMovingKeyboardBiosEvents
import SlispCompiler.Correctness.FullImageEvalIngressLiveBiosEvents
import SlispCompiler.Correctness.FullImageCompileDispatchLiveBiosEvents
import SlispCompiler.Correctness.FullImageNativeDispatchSourceComplete
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
/- Both actual Eval ingresses and native dispatch reach the every original native guard outcome through full Evlis, middle,
Apply, JMP448 and tight GC returns its original caller with the source-collected
result. The specific Evlis and Apply child duties remain explicit; no global Eval oracle
or successful machine history is assumed. Aided by Muse Spark and Codex. -/
theorem fullCompile_eval_ingress_original_current_application_child_resource_source_moving_keyboard_bios_events_terminal
    (ingress : FullImageEvalIngress) (auxiliary : Bool)
    (worldBefore worldMiddle worldAfter : SectorLisp.X86.BiosWorld)
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {input argumentsOut current : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {node limit spareReserve evlisReserve applyReserve sourceNext : Nat} {keyboardCursor : SectorLisp.X86.Word}
    {function arguments localEnvironment values result sourceRoot : Ptr} {sourceHeap : Heap}
    {firstEvents secondEvents : List SectorLisp.X86.BiosEvent}
    {policy : AssemblyConcrete.StackPolicy} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (cell : AssemblyLisp.fetch input.eval (.cell node)=some (function,arguments))
    (sequenced : SectorLisp.X86.RuntimeEvlisResourceBudget policy limit input arguments localEnvironment argumentsOut values firstEvents evlisReserve)
    (applied : SectorLisp.X86.RuntimeApplyResourceBudget policy limit argumentsOut function values localEnvironment current result secondEvents applyReserve)
    (notQuote : function≠.atom 12) (notCond : function≠.atom 18)
    (sourceGc : AssemblyLisp.CarFirstHeapCollect input.eval.data.next current.eval.data.heap current.eval.data.next result sourceHeap sourceNext sourceRoot)
    (gcFits : AssemblyConcrete.GcStackFits policy current result)
    (gcCapacity : ∀ tree,Represents current.eval.data.heap result tree → current.eval.data.next+tree.cells<8192)
    (firstObserved : SectorLisp.X86.observeBiosEvents worldBefore firstEvents=some worldMiddle)
    (child : FullImageEvlisLocalResourceMovingKeyboardBiosGoal image limit environment profiles haltProfile waitProfile
      input argumentsOut arguments localEnvironment values firstEvents evlisReserve worldBefore worldMiddle)
    (applyChild : FullImageApplyLocalResourceMovingKeyboardBiosGoal image limit environment profiles haltProfile waitProfile
      argumentsOut current function values localEnvironment result secondEvents applyReserve worldMiddle worldAfter)
    (staticBound : image.initialHeap.size≤input.eval.data.next) (invariant : SectorLisp.X86.RuntimeRecursiveInvariant input)
    (pre : FullImageCallPre image input before.bus.machine.arch limit
      (15904+AssemblyConcrete.applicationStackReserve policy current result evlisReserve applyReserve+spareReserve) localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch worldBefore keyboardCursor)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (ingress.offset image))
    (word : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.cell node))
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final count events finalCursor,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps count before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution count before.bus.machine.arch final.bus.machine.arch worldBefore worldAfter (firstEvents++secondEvents) ∧
      AssemblyConcrete.Eval SectorLisp.X86.readerMachineContext ⟨0,2⟩ input (.cell node) localEnvironment
        (AssemblyConcrete.runtimeCollect current sourceHeap sourceNext) sourceRoot (firstEvents++secondEvents) ∧
      FullImageEvalSourceTerminalFirmwareReturn image (AssemblyConcrete.runtimeCollect current sourceHeap sourceNext) before final limit
        (15904+AssemblyConcrete.applicationStackReserve policy current result evlisReserve applyReserve+spareReserve) localEnvironment sourceRoot ∧ FullImageKeyboardEnvironment final.bus.machine.arch worldAfter finalCursor := by
  have boundary := fullCompile_initial_stack_boundary compiled data pre.dataSegment
  obtain ⟨start,dispatchBefore,headEvents,found,headRun,headCore,headBios,headCommon,headIP,headRegs,headSegments,headMemory,headWords,headQuiet⟩ :=
    fullCompile_eval_ingress_guard_live_bios_events ingress worldBefore profiles haltProfile waitProfile compiled pre boundary entry (by omega) platform quiet
  have dispatchWord : dispatchBefore.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.cell node) :=
    (congrFun headRegs .ax).trans word
  obtain ⟨middle,dispatchCount,dispatchEvents,dispatchRun,dispatchCore,dispatchBios,dispatchObserved,selected,common,regs,segments,memory,words,dispatchQuiet⟩ :=
    fullCompile_native_dispatch_live_bios_events worldBefore profiles haltProfile waitProfile compiled headCommon found headIP headQuiet.queue
      (headQuiet.cursor.trans headIP) platform {headQuiet.toNativeReady with inputs:=rfl}
  have search := fullCompile_native_word_search_source_complete compiled
    (Nat.le_of_lt (fullCompile_initial_heap_word_capacity compiled)) nodeBound
  rw [dispatchWord] at selected
  change FullImageNativeDispatchResult image (fullImageNativeWordSearch (image.initialHeap.size+1)
    (List.range image.initialHeap.size) (BitVec.ofNat 16 (32768+4*node))) middle.bus.machine.arch at selected
  rw [search] at selected
  obtain ⟨site,originalCell,siteFound,selectedOriginal,middleIP⟩ := selected
  rcases originalCell with ⟨originalHead,tail⟩
  have selectedSource : image.initialHeap.toList[node]?=some (originalHead,tail) := by simpa [imageHeap] using selectedOriginal
  have middleWord : middle.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.cell node) := (congrFun regs .ax).trans dispatchWord
  have middleSP : middle.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp :=
    (congrFun regs .sp).trans (congrFun headRegs .sp)
  have middleData := (data.readonly headMemory).readonly memory
  have middleStub : FullImageTeletypeStubLoaded middle.bus.machine.arch :=
    (stub.memory_frame headMemory).memory_frame memory
  obtain ⟨final,tailCount,tailEvents,finalCursor,tailRun,tailCore,tailBios,meaning,post,finalKeyboard⟩ :=
    fullCompile_native_current_application_total_child_resource_source_moving_keyboard_bios_events_terminal auxiliary
      worldBefore worldMiddle worldAfter profiles haltProfile waitProfile compiled nodeBound selectedSource siteFound cell sequenced applied notQuote notCond sourceGc
      gcFits gcCapacity firstObserved child applyChild staticBound invariant common middleStub ((keyboard.memory_frame headMemory).memory_frame memory) middleData middleIP middleWord platform {dispatchQuiet with inputs:=rfl}
  have returnIP : final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by
    rw [post.returnIP,middleSP];exact (words _).trans (headWords _)
  have returnSP : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 := by rw [post.returnSP,middleSP]
  have callers (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bounded : offset.toNat+1<32768) :=
    ((post.callerWords offset (by rw [middleSP];exact above) bounded).trans (words offset)).trans (headWords offset)
  exact ⟨final,_,_,finalCursor,RunControl.steps_trans (RunControl.steps_trans headRun dispatchRun) tailRun,
    fullImageGcArchitectureCore_steps_trans (fullImageGcArchitectureCore_steps_trans headCore dispatchCore) tailCore,
    by simpa using SectorLisp.X86.bios_execution_append (SectorLisp.X86.bios_execution_append headBios dispatchBios) tailBios,meaning,
    ⟨⟨post.resultWord,post.resultBound,returnIP,returnSP,post.common,post.data,callers,
      {post.quiet with inputs:=post.quiet.inputs.trans (dispatchQuiet.inputs.trans headQuiet.inputs)}⟩,post.firmware⟩,finalKeyboard⟩
end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_eval_ingress_original_current_application_child_resource_source_moving_keyboard_bios_events_terminal
