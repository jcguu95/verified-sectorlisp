import SlispCompiler.Correctness.FullImageEvconSourcePredicateReturnMovingKeyboardBiosEvents
import SlispCompiler.Correctness.FullImageEvconReturnFirmwareBiosEvents
import SlispCompiler.Correctness.FullImageCurrentDataFrame
import SlispCompiler.Correctness.FullImageSourceReturnResources

/- Effectful NIL predicates resume Evcon using the current semantic heap.
No unchanged heap/world or empty observations. Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 1000000

theorem fullCompile_evcon_source_skip_moving_keyboard_bios_events
    (worldBefore worldAfter : SectorLisp.X86.BiosWorld) (reader : AssemblyReader.ReaderContext) (printer : AssemblyPrinter.PrintContext)
    (auxiliary : Bool) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {input tested : AssemblyConcrete.RuntimeEvalState}
    {observations : List SectorLisp.X86.BiosEvent} {keyboardCursor : SectorLisp.X86.Word}
    {before : InputControl.State Memory} {limit reserve childReserve : Nat}
    {localEnvironment clauses clause rest payload ignored tail expression : Ptr} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (source : AssemblyConcrete.Eval reader printer input expression localEnvironment tested (.atom 0) observations)
    (implementation : FullImageEvalIngressSourceMovingKeyboardBiosImplementation .patched image input tested expression localEnvironment (.atom 0) observations
      worldBefore worldAfter limit childReserve environment profiles haltProfile waitProfile)
    (pre : FullImageCallPre image input before.bus.machine.arch limit reserve localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch worldBefore keyboardCursor)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=390)
    (covered : 4+childReserve≤reserve) (nativeReserve : 15904≤childReserve)
    (clauseCell : AssemblyLisp.fetch input.eval clauses=some (clause,rest))
    (testCell : AssemblyLisp.fetch input.eval clause=some (expression,payload))
    (currentTail : AssemblyLisp.fetch tested.eval clauses=some (ignored,tail))
    (clausesWord : before.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr clauses)
    (clausesBound : SectorLisp.X86.PtrInHeap input.eval.data.next clauses)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final predicateCount events finalCursor,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps (predicateCount+8) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (predicateCount+8) before.bus.machine.arch final.bus.machine.arch worldBefore worldAfter observations ∧
      final.bus.machine.arch.ip=390 ∧ final.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr tail ∧
      SectorLisp.X86.PtrInHeap tested.eval.data.next tail ∧ final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp ∧
      FullImageCallPre image tested final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧ FullImageStackBoundary final.bus.machine.arch ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch worldAfter finalCursor := by
  obtain ⟨returned,predicateCount,predicateEvents,finalCursor,predicateRun,predicateCore,predicateBios,returnedIP,nilAX,nilBound,
    returnedSP,saved,returnedCommon,returnedData,returnedBoundary,predicateWords,predicateQuiet,returnedStub,returnedKeyboard⟩ :=
    fullCompile_evcon_source_predicate_return_moving_keyboard_bios_events worldBefore worldAfter reader printer auxiliary profiles haltProfile waitProfile
      compiled source implementation pre stub keyboard data entry covered nativeReserve clauseCell testCell clausesWord clausesBound platform quiet
  have lower : 2≤(before.bus.machine.arch.regs .sp).toNat := by have := pre.room.lower;omega
  have returnedNat : (returned.bus.machine.arch.regs .sp).toNat=(before.bus.machine.arch.regs .sp).toNat-2 := by
    rw [returnedSP];exact SectorLisp.X86.word_decrement_toNat _ 2 lower
  have upper : (returned.bus.machine.arch.regs .sp).toNat+3<32768 := by rw [returnedNat];have := pre.room.upper;omega
  obtain ⟨final,skipEvents,skipRun,skipCore,skipBios,finalIP,tailWord,tailBound,nilWord,skipSP,skipSI,finalCommon,skipWords,skipQuiet,skipMemory,skipStub⟩ :=
    fullCompile_evcon_return_skip_firmware_bios_events worldAfter auxiliary profiles haltProfile waitProfile compiled returnedCommon returnedStub
      returnedIP upper nilAX saved currentTail platform {predicateQuiet with inputs:=rfl}
  have finalSP : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := by rw [skipSP,returnedSP,BitVec.sub_add_cancel]
  have common := pre.source_eval_same_sp source finalCommon finalSP
  have loaded := returnedData.ss_words returnedCommon.stackSegment finalCommon.stackSegment skipWords
  have boundary := fullCompile_initial_stack_boundary compiled loaded common.dataSegment
  have core := fullImageGcArchitectureCore_steps_trans predicateCore skipCore
  have appended := SectorLisp.X86.bios_execution_append predicateBios skipBios
  have count : (4+predicateCount)+4=predicateCount+8 := by omega
  rw [count] at core appended
  have bios : SectorLisp.X86.BiosExecution (predicateCount+8) before.bus.machine.arch final.bus.machine.arch worldBefore worldAfter observations :=
    by simpa only [List.append_nil] using appended
  exact ⟨final,predicateCount,_,finalCursor,RunControl.steps_trans predicateRun skipRun,core,bios,finalIP,tailWord,tailBound,finalSP,common,loaded,boundary,
    fun offset above bounded => (skipWords offset).trans (predicateWords offset above bounded),
    {skipQuiet with inputs:=skipQuiet.inputs.trans predicateQuiet.inputs},skipStub,returnedKeyboard.memory_frame skipMemory⟩

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_evcon_source_skip_moving_keyboard_bios_events
