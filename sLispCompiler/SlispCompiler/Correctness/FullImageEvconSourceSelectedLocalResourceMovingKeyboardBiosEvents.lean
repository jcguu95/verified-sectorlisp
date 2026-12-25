import SlispCompiler.Correctness.FullImageEvconSourcePredicateReturnMovingKeyboardBiosEvents
import SlispCompiler.Correctness.FullImageEvconSelectedKeyboardBiosEvents
import SlispCompiler.Correctness.FullImageSourceReturnResources

/- General selected Evcon with effectful predicates, current-heap rereads and
actual native body ingress. Predicate and body use distinct reserves at their actual stack offsets.
Only the specific patched predicate and native body firmware duties are premises; the full mutual proof must discharge them.
Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

theorem fullCompile_evcon_source_selected_local_resource_moving_keyboard_bios_events
    (worldBefore worldMiddle worldAfter : SectorLisp.X86.BiosWorld) (reader : AssemblyReader.ReaderContext) (printer : AssemblyPrinter.PrintContext)
    (auxiliary : Bool) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {input tested output : AssemblyConcrete.RuntimeEvalState}
    {predicateObservations bodyObservations : List SectorLisp.X86.BiosEvent}
    {keyboardCursor : SectorLisp.X86.Word}
    {before : InputControl.State Memory} {limit reserve childReserve : Nat}
    {localEnvironment clauses clause rest currentClause currentRest payload ignored bodyTail bodyRest expression bodyExpression predicate result : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (predicateSource : AssemblyConcrete.Eval reader printer input expression localEnvironment tested predicate predicateObservations)
    (predicateImplementation : FullImageEvalIngressSourceMovingKeyboardBiosImplementation .patched image input tested expression localEnvironment predicate predicateObservations
      worldBefore worldMiddle limit childReserve environment profiles haltProfile waitProfile)
    (nonNil : predicate≠.atom 0)
    (bodySource : AssemblyConcrete.Eval reader printer tested bodyExpression localEnvironment output result bodyObservations)
    (bodyImplementation : FullImageEvalIngressSourceMovingKeyboardBiosImplementation .native image tested output bodyExpression localEnvironment result bodyObservations
      worldMiddle worldAfter limit reserve environment profiles haltProfile waitProfile)
    (pre : FullImageCallPre image input before.bus.machine.arch limit reserve localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch worldBefore keyboardCursor)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (entry : before.bus.machine.arch.ip=390)
    (covered : 4+childReserve≤reserve) (nativeReserve : 15904≤childReserve)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (clausesCell : AssemblyLisp.fetch input.eval clauses=some (clause,rest))
    (testCell : AssemblyLisp.fetch input.eval clause=some (expression,payload))
    (currentCell : AssemblyLisp.fetch tested.eval clauses=some (currentClause,currentRest))
    (tailCell : AssemblyLisp.fetch tested.eval currentClause=some (ignored,bodyTail))
    (bodyCell : AssemblyLisp.fetch tested.eval bodyTail=some (bodyExpression,bodyRest))
    (clausesWord : before.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr clauses)
    (clausesBound : SectorLisp.X86.PtrInHeap input.eval.data.next clauses)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final predicateCount bodyCount events finalCursor,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps (12+predicateCount+bodyCount) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (12+predicateCount+bodyCount) before.bus.machine.arch final.bus.machine.arch worldBefore worldAfter (predicateObservations++bodyObservations) ∧
      AssemblyConcrete.Evcon reader printer input clauses localEnvironment output result (predicateObservations++bodyObservations) ∧
      FullImageEvalSourceFirmwareReturn image output before final limit reserve localEnvironment result ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch worldAfter finalCursor := by
  obtain ⟨returned,predicateCount,predicateEvents,predicateCursor,predicateRun,predicateCore,predicateBios,returnedIP,predicateWord,predicateBound,
    returnedSP,saved,returnedCommon,returnedData,returnedBoundary,predicateWords,predicateQuiet,returnedStub,returnedKeyboard⟩ :=
    fullCompile_evcon_source_predicate_return_moving_keyboard_bios_events worldBefore worldMiddle reader printer auxiliary profiles haltProfile waitProfile compiled predicateSource predicateImplementation
      pre stub keyboard data entry covered nativeReserve clausesCell testCell clausesWord clausesBound platform quiet
  have lower : 2≤(before.bus.machine.arch.regs .sp).toNat := by have := pre.room.lower;omega
  have returnedNat : (returned.bus.machine.arch.regs .sp).toNat=(before.bus.machine.arch.regs .sp).toNat-2 := by
    rw [returnedSP];exact SectorLisp.X86.word_decrement_toNat _ 2 lower
  have returnedUpper : (returned.bus.machine.arch.regs .sp).toNat+3<32768 := by rw [returnedNat];omega
  have floor : 4096≤(returned.bus.machine.arch.regs .sp).toNat := by rw [returnedNat];have := pre.room.lower;omega
  have nonzero := SectorLisp.X86.evcon_non_nil_word returnedCommon.representation.runtime.evaluation.heap.capacity predicateBound predicateWord nonNil
  have freshPredicate : FullImageGcRecursiveEventQuiet returned returned := {predicateQuiet with inputs:=rfl}
  obtain ⟨landed,selectedEvents,selectedRun,selectedCore,selectedBios,landedIP,bodyWord,bodyBound,landedDI,landedSP,landedSI,
    landedCommon,landedData,selectedWords,selectedQuiet,landedStub,landedKeyboard⟩ :=
    fullCompile_evcon_return_selected_native_body_keyboard_bios_events worldMiddle auxiliary profiles haltProfile waitProfile compiled returnedCommon returnedStub returnedKeyboard returnedData
      returnedIP returnedUpper (show 2+0≤childReserve by omega) floor nonzero saved currentCell tailCell bodyCell platform freshPredicate
  have originalSP : landed.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := by rw [landedSP,returnedSP,BitVec.sub_add_cancel]
  have restoredCommon := pre.source_eval_same_sp predicateSource landedCommon originalSP
  have parentNative : 15904≤reserve := by omega
  have landedUpper : (landed.bus.machine.arch.regs .sp).toNat+3<32768 := by rw [originalSP];exact upper
  have freshSelected : FullImageGcRecursiveEventQuiet landed landed := {selectedQuiet with inputs:=rfl}
  obtain ⟨final,bodyCount,bodyEvents,finalCursor,bodyRun,bodyCore,bodyBios,bodyMeaning,post,finalKeyboard⟩ :=
    bodyImplementation landed predicateCursor restoredCommon landedStub landedData landedKeyboard landedIP parentNative bodyBound bodyWord landedUpper platform freshSelected
  have bodyCaller (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bounded : offset.toNat+1<32768) :
      SectorLisp.X86.loadWord landed.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset :=
    (selectedWords offset (by rw [returnedNat];have := pre.room.lower;omega) bounded).trans (predicateWords offset above bounded)
  have finalIP : final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by
    rw [post.returnIP,originalSP];exact bodyCaller _ (Nat.le_refl _) pre.room.upper
  have finalSP : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 := by rw [post.returnSP,originalSP]
  have callers (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bounded : offset.toNat+1<32768) :
      SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset :=
    (post.callerWords offset (by rw [originalSP];exact above) bounded).trans (bodyCaller offset above bounded)
  have core := fullImageGcArchitectureCore_steps_trans predicateCore (fullImageGcArchitectureCore_steps_trans selectedCore bodyCore)
  have appended := SectorLisp.X86.bios_execution_append predicateBios (SectorLisp.X86.bios_execution_append selectedBios bodyBios)
  have count : (4+predicateCount)+(8+bodyCount)=12+predicateCount+bodyCount := by omega
  rw [count] at core appended
  have bios : SectorLisp.X86.BiosExecution (12+predicateCount+bodyCount) before.bus.machine.arch final.bus.machine.arch worldBefore worldAfter (predicateObservations++bodyObservations) := by simpa using appended
  have resumed : FullImageGcRecursiveEventQuiet before final := {post.quiet with inputs:=post.quiet.inputs.trans (selectedQuiet.inputs.trans predicateQuiet.inputs)}
  have source : AssemblyConcrete.Evcon reader printer input clauses localEnvironment output result (predicateObservations++bodyObservations) := by
    simpa using AssemblyConcrete.Evcon.selected clausesCell testCell predicateSource nonNil currentCell tailCell bodyCell bodySource
  have common := pre.source_evcon_return source post.common finalSP upper
  have boundary := fullCompile_initial_stack_boundary compiled post.data common.dataSegment
  exact ⟨final,predicateCount,bodyCount,_,finalCursor,RunControl.steps_trans predicateRun (RunControl.steps_trans selectedRun bodyRun),core,bios,source,
    ⟨⟨post.resultWord,post.resultBound,finalIP,finalSP,common,post.data,callers,resumed⟩,post.firmware⟩,post.data,finalKeyboard⟩


end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_evcon_source_selected_local_resource_moving_keyboard_bios_events
