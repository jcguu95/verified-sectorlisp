import SlispCompiler.Correctness.FullImageTerminalNativeRetEvents
import SlispCompiler.Correctness.FullImageTerminalNativeCurrentQuoteTotalSourceKeyboardBiosEvents
import SlispCompiler.Correctness.FullImageNativeCurrentQuoteTotalSourceKeyboardBiosEvents
import SlispCompiler.Correctness.FullImageEvalIngressLiveBiosEvents
import SlispCompiler.Correctness.FullImageCompileDispatchLiveBiosEvents
import SlispCompiler.Correctness.FullImageNativeDispatchSourceComplete
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
/- Both original Eval ingresses execute current QUOTE across every actual
compiler guard outcome. Aided by Muse Spark and Codex. -/
theorem fullCompile_eval_ingress_original_current_quote_source_keyboard_bios_events_terminal
    (ingress : FullImageEvalIngress) (world : SectorLisp.X86.BiosWorld)
    (reader : AssemblyReader.ReaderContext) (printer : AssemblyPrinter.PrintContext)
    (auxiliary : Bool) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {keyboardCursor : SectorLisp.X86.Word}
    {before : InputControl.State Memory} {limit reserve address : Nat} {localEnvironment arguments result rest : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (ingress.offset image))
    (nativeReserve : 15904≤reserve)
    (cell : AssemblyLisp.fetch semantic.eval (.cell address)=some (.atom 12,arguments))
    (argumentCell : AssemblyLisp.fetch semantic.eval arguments=some (result,rest))
    (word : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.cell address))
    (nodeBound : address<image.initialHeap.size)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final count events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps count before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution count before.bus.machine.arch final.bus.machine.arch world world [] ∧
      AssemblyConcrete.Eval reader printer semantic (.cell address) localEnvironment semantic result [] ∧
      FullImageEvalSourceTerminalFirmwareReturn image semantic before final limit reserve localEnvironment result ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  have boundary := fullCompile_initial_stack_boundary compiled data pre.dataSegment
  obtain ⟨start,dispatchBefore,headEvents,found,headRun,headCore,headBios,headCommon,headIP,headRegs,headSegments,headMemory,headWords,headQuiet⟩ :=
    fullCompile_eval_ingress_guard_live_bios_events ingress world profiles haltProfile waitProfile compiled pre boundary entry nativeReserve platform quiet
  have dispatchWord : dispatchBefore.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.cell address) :=
    (congrFun headRegs .ax).trans word
  obtain ⟨middle,dispatchCount,dispatchEvents,dispatchRun,dispatchCore,dispatchBios,dispatchObserved,selected,common,regs,segments,memory,words,dispatchQuiet⟩ :=
    fullCompile_native_dispatch_live_bios_events world profiles haltProfile waitProfile compiled headCommon found headIP headQuiet.queue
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
  obtain ⟨final,tailCount,tailEvents,tailRun,tailCore,tailBios,meaning,post,finalKeyboard⟩ :=
    fullCompile_native_current_quote_total_source_keyboard_bios_events_terminal world reader printer auxiliary profiles haltProfile waitProfile compiled
      nodeBound selectedSource nativeReserve common middleStub middleKeyboard middleData siteFound middleIP cell argumentCell middleWord platform {dispatchQuiet with inputs:=rfl}
  have returnIP : final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by
    rw [post.returnIP,middleSP];exact (words _).trans (headWords _)
  have returnSP : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 := by rw [post.returnSP,middleSP]
  have callers (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bounded : offset.toNat+1<32768) :=
    ((post.callerWords offset (by rw [middleSP];exact above) bounded).trans (words offset)).trans (headWords offset)
  exact ⟨final,_,_,RunControl.steps_trans (RunControl.steps_trans headRun dispatchRun) tailRun,
    fullImageGcArchitectureCore_steps_trans (fullImageGcArchitectureCore_steps_trans headCore dispatchCore) tailCore,
    by simpa using SectorLisp.X86.bios_execution_append (SectorLisp.X86.bios_execution_append headBios dispatchBios) tailBios,meaning,
    ⟨⟨post.resultWord,post.resultBound,returnIP,returnSP,post.common,post.data,callers,
      {post.quiet with inputs:=post.quiet.inputs.trans (dispatchQuiet.inputs.trans headQuiet.inputs)}⟩,post.firmware⟩,finalKeyboard⟩
end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_eval_ingress_original_current_quote_source_keyboard_bios_events_terminal
