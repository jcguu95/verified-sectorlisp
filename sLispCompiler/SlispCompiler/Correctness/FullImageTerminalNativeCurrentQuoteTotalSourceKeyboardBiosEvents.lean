import SlispCompiler.Correctness.FullImageTerminalNativeRetEvents
import SlispCompiler.Correctness.FullImageTerminalNativeSourceQuoteBoundaryKeyboardBiosEvents
import SlispCompiler.Correctness.FullImageTerminalLabel5QuoteSourceMemoryBiosEvents
import SlispCompiler.Correctness.FullImageNativeSourceCurrentGuardRejectKeyboardBiosEvents
import SlispCompiler.Correctness.FullImageNativeSourceQuoteBoundaryKeyboardBiosEvents
import SlispCompiler.Correctness.FullImageLabel5QuoteSourceMemoryBiosEvents
import SlispCompiler.Correctness.FullCompileInitialPointerBounds
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
/- Every original guard outcome for current QUOTE constructs the same source
return with the original resources and BIOS bytes. No child IH is needed.
Aided by Muse Spark and Codex. -/
theorem fullCompile_native_current_quote_total_source_keyboard_bios_events_terminal
    (world : SectorLisp.X86.BiosWorld)
    (reader : AssemblyReader.ReaderContext) (printer : AssemblyPrinter.PrintContext)
    (auxiliary : Bool) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {keyboardCursor : SectorLisp.X86.Word}
    {before : InputControl.State Memory} {limit reserve address site : Nat} {localEnvironment arguments result rest originalHead originalTail : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (nodeBound : address<image.initialHeap.size)
    (original : image.initialHeap.toList[address]?=some (originalHead,originalTail))
    (nativeReserve : 15904≤reserve)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (found : lookupLabel image.labels (1000+address)=.ok site)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site)
    (cell : AssemblyLisp.fetch semantic.eval (.cell address)=some (.atom 12,arguments))
    (argumentCell : AssemblyLisp.fetch semantic.eval arguments=some (result,rest))
    (word : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.cell address))
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final count events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps count before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution count before.bus.machine.arch final.bus.machine.arch world world [] ∧
      AssemblyConcrete.Eval reader printer semantic (.cell address) localEnvironment semantic result [] ∧
      FullImageEvalSourceTerminalFirmwareReturn image semantic before final limit reserve localEnvironment result ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  cases passed : (((SectorLisp.X86.encodePtr (.atom 12)-BitVec.ofNat 16 (pointerWord originalHead))==0) &&
      ((SectorLisp.X86.encodePtr arguments-BitVec.ofNat 16 (pointerWord originalTail))==0))
  · obtain ⟨label5,middle,headEvents,labelFound,headRun,headCpu,headCore,headBios,middleIP,middleAX,middleSP,middleSI,
      middleCommon,middleData,middleBoundary,headWords,headQuiet,middleStub,middleKeyboard⟩ :=
      fullCompile_native_source_current_guard_reject_keyboard_bios_events world profiles haltProfile waitProfile compiled nodeBound original
        pre stub keyboard data nativeReserve found entry cell word passed platform quiet
    obtain ⟨final,tailCount,tailEvents,tailRun,tailCore,tailBios,meaning,post,tailMemory⟩ :=
      fullCompile_label5_quote_source_memory_bios_events_terminal world reader printer auxiliary profiles haltProfile waitProfile compiled
        middleCommon middleStub middleData labelFound middleIP cell argumentCell middleAX
        (Nat.lt_trans nodeBound (fullCompile_initial_heap_word_capacity compiled)) platform {headQuiet with inputs:=rfl}
    have caller : final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by
      rw [post.returnIP,middleSP];exact headWords _ (Nat.le_refl _) pre.room.upper
    have stack : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 := by rw [post.returnSP,middleSP]
    exact ⟨final,_,_,RunControl.steps_trans headRun tailRun,fullImageGcArchitectureCore_steps_trans headCore tailCore,
      by simpa using SectorLisp.X86.bios_execution_append headBios tailBios,meaning,
      ⟨⟨post.resultWord,post.resultBound,caller,stack,post.common,post.data,
        fun offset above bounded => (post.callerWords offset (by rw [middleSP];exact above) bounded).trans (headWords offset above bounded),
        {post.quiet with inputs:=post.quiet.inputs.trans headQuiet.inputs}⟩,post.firmware⟩,middleKeyboard.memory_frame tailMemory⟩
  · have fields := Bool.and_eq_true_iff.mp passed
    have carWord := (nativeSource_word_sub_zero _ _).mp fields.1
    have cdrWord := (nativeSource_word_sub_zero _ _).mp fields.2
    have headEq := fullCompile_original_head_word_equal_quote compiled original carWord
    subst originalHead
    have restoredReserve : reserve-2+2=reserve := by omega
    have floor : 4098≤(before.bus.machine.arch.regs .sp).toNat := by have := pre.room.lower;omega
    have boundary := fullCompile_initial_stack_boundary compiled data pre.dataSegment
    obtain ⟨reject,final,events,rejectFound,run,core,cpu,bios,source,resultWord,resultBound,returnIP,returnSP,si,common,finalBoundary,callers,finalQuiet,dataFrame,firmware,finalKeyboard⟩ :=
      fullCompile_native_source_quote_boundary_keyboard_return_bios_events_terminal (childReserve:=reserve-2) world reader printer profiles haltProfile waitProfile
        compiled nodeBound original pre stub keyboard boundary floor (by omega) found entry quiet.queue quiet.cursor cell argumentCell cdrWord word platform quiet.toNativeReady
    rw [restoredReserve] at common
    exact ⟨final,15,events,run,core,bios,source,
      ⟨⟨resultWord,resultBound,returnIP,returnSP,common,dataFrame data,callers,finalQuiet⟩,firmware⟩,finalKeyboard⟩
end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_native_current_quote_total_source_keyboard_bios_events_terminal
