import SlispCompiler.Correctness.FullImageEvconPredicateCallKeyboardBiosEvents
import SlispCompiler.Correctness.FullImageEvalIngressMovingKeyboardBiosInterface
import SlispCompiler.Correctness.FullImageEvalAtomSourceLiveBiosEvents

/- General actual predicate execution with changing heaps and BIOS worlds. The
specific patched child firmware implementation is an explicit mutual proof obligation, not a
selected successful history.
Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

theorem fullCompile_evcon_source_predicate_return_moving_keyboard_bios_events
    (worldBefore worldAfter : SectorLisp.X86.BiosWorld) (reader : AssemblyReader.ReaderContext) (printer : AssemblyPrinter.PrintContext)
    (_auxiliary : Bool) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic output : AssemblyConcrete.RuntimeEvalState} {observations : List SectorLisp.X86.BiosEvent}
    {keyboardCursor : SectorLisp.X86.Word}
    {before : InputControl.State Memory} {limit reserve childReserve : Nat}
    {localEnvironment clauses clause rest payload expression predicate : Ptr} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (_source : AssemblyConcrete.Eval reader printer semantic expression localEnvironment output predicate observations)
    (implementation : FullImageEvalIngressSourceMovingKeyboardBiosImplementation .patched image semantic output expression localEnvironment predicate observations
      worldBefore worldAfter limit childReserve environment profiles haltProfile waitProfile)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch worldBefore keyboardCursor)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (entry : before.bus.machine.arch.ip=390)
    (covered : 4+childReserve≤reserve) (nativeReserve : 15904≤childReserve)
    (clauseCell : AssemblyLisp.fetch semantic.eval clauses=some (clause,rest))
    (testCell : AssemblyLisp.fetch semantic.eval clause=some (expression,payload))
    (clausesWord : before.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr clauses)
    (clausesBound : SectorLisp.X86.PtrInHeap semantic.eval.data.next clauses)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final predicateCount events finalCursor,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps (4+predicateCount) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (4+predicateCount) before.bus.machine.arch final.bus.machine.arch worldBefore worldAfter observations ∧
      final.bus.machine.arch.ip=397 ∧ final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr predicate ∧
      SectorLisp.X86.PtrInHeap output.eval.data.next predicate ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=SectorLisp.X86.encodePtr clauses ∧
      FullImageCallPre image output final.bus.machine.arch limit childReserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧ FullImageStackBoundary final.bus.machine.arch ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch worldAfter finalCursor := by
  obtain ⟨called,callEvents,callRun,callCore,callBios,callIP,testWord,testBound,callDI,callSI,callSP,returnWord,saved,
    callCommon,callData,callWords,callQuiet,callStub,callKeyboard⟩ :=
    fullCompile_evcon_predicate_call_keyboard_bios_events worldBefore profiles haltProfile waitProfile compiled pre stub keyboard data entry covered nativeReserve
      clauseCell testCell clausesWord clausesBound platform quiet
  have lower : 2≤(before.bus.machine.arch.regs .sp).toNat := by have := pre.room.lower;omega
  have firstNat : (before.bus.machine.arch.regs .sp-2).toNat=(before.bus.machine.arch.regs .sp).toNat-2 :=
    SectorLisp.X86.word_decrement_toNat _ 2 lower
  have secondLower : 2≤(before.bus.machine.arch.regs .sp-2).toNat := by rw [firstNat];have := pre.room.lower;omega
  have secondNat : (before.bus.machine.arch.regs .sp-2-2).toNat=(before.bus.machine.arch.regs .sp-2).toNat-2 := by
    simpa using SectorLisp.X86.word_decrement_toNat (before.bus.machine.arch.regs .sp-2) 2 secondLower
  have calledNat : (called.bus.machine.arch.regs .sp).toNat=(before.bus.machine.arch.regs .sp).toNat-4 := by rw [callSP,secondNat,firstNat];omega
  have upper : (called.bus.machine.arch.regs .sp).toNat+3<32768 := by rw [calledNat];have := pre.room.upper;have := pre.room.lower;omega
  have slotNat : (called.bus.machine.arch.regs .sp+2).toNat=(called.bus.machine.arch.regs .sp).toNat+2 := by
    have two : (2 : Word).toNat=2 := by decide
    simp only [BitVec.toNat_add,two];omega
  have fresh : FullImageGcRecursiveEventQuiet called called := {callQuiet with inputs:=rfl}
  obtain ⟨final,predicateCount,predicateEvents,finalCursor,predicateRun,predicateCore,predicateBios,predicateMeaning,post,finalKeyboard⟩ :=
    implementation called keyboardCursor callCommon callStub callData callKeyboard callIP nativeReserve testBound testWord upper platform fresh
  have finalIP : final.bus.machine.arch.ip=397 := post.returnIP.trans returnWord
  have finalSP : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 := by rw [post.returnSP,callSP,BitVec.sub_add_cancel]
  have savedClauses : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=SectorLisp.X86.encodePtr clauses := by
    rw [post.returnSP]
    exact (post.callerWords _ (by rw [slotNat];omega) (by rw [slotNat];omega)).trans saved
  have callers (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bounded : offset.toNat+1<32768) :
      SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset :=
    (post.callerWords offset (by rw [calledNat];omega) bounded).trans (callWords offset above bounded)
  have bios : SectorLisp.X86.BiosExecution (4+predicateCount) before.bus.machine.arch final.bus.machine.arch worldBefore worldAfter observations := by
    simpa using SectorLisp.X86.bios_execution_append callBios predicateBios
  exact ⟨final,predicateCount,_,finalCursor,RunControl.steps_trans callRun predicateRun,fullImageGcArchitectureCore_steps_trans callCore predicateCore,
    bios,finalIP,post.resultWord,post.resultBound,finalSP,savedClauses,post.common,post.data,fullCompile_initial_stack_boundary compiled post.data post.common.dataSegment,callers,
    {post.quiet with inputs:=post.quiet.inputs.trans callQuiet.inputs},post.firmware,finalKeyboard⟩


end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_evcon_source_predicate_return_moving_keyboard_bios_events
