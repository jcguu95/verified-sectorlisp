import SlispCompiler.Correctness.FullImageRuntimeCondEntryKeyboardBiosEvents
import SlispCompiler.Correctness.FullImageEvconLocalResourceMovingKeyboardBiosGoal
import SlispCompiler.Correctness.FullImageCurrentDataFrame

/- Full resource Evcon at the actual runtime415 COND route, retaining changing
heaps, arbitrary BIOS observations/worlds and the current caller contract.
Aided by Muse Spark and Codex. -/
/- Moving-cursor adaptation: the actual Evcon child cursor is propagated
   through every original silent dispatch/guard prefix. Original source
   reserves, caller and firmware returns are unchanged.
   Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

theorem fullCompile_runtime_cond_child_resource_moving_keyboard_return_bios_events
    (worldBefore worldAfter : SectorLisp.X86.BiosWorld)
    (_auxiliary : Bool) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic output : AssemblyConcrete.RuntimeEvalState} {observations : List SectorLisp.X86.BiosEvent}
    {policy : AssemblyConcrete.StackPolicy}
    {keyboardCursor : SectorLisp.X86.Word}
    {before : InputControl.State Memory} {limit spareReserve sourceReserve address : Nat}
    {localEnvironment clauses result : Ptr} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (_source : SectorLisp.X86.RuntimeEvconResourceBudget policy limit semantic clauses localEnvironment output result observations sourceReserve)
    (_observed : SectorLisp.X86.observeBiosEvents worldBefore observations=some worldAfter)
    (invariant : SectorLisp.X86.RuntimeRecursiveInvariant semantic)
    (child : FullImageEvconLocalResourceMovingKeyboardBiosGoal image limit environment profiles haltProfile waitProfile
      semantic output clauses localEnvironment result observations sourceReserve worldBefore worldAfter)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit (15904+sourceReserve+spareReserve) localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch worldBefore keyboardCursor)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=415)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (cell : AssemblyLisp.fetch semantic.eval (.cell address)=some (.atom 18,clauses))
    (word : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.cell address))
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final clauseCount events finalCursor,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps (7+clauseCount) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (7+clauseCount) before.bus.machine.arch final.bus.machine.arch worldBefore worldAfter observations ∧
      SectorLisp.X86.observeBiosEvents worldBefore observations=some worldAfter ∧
      AssemblyConcrete.Eval SectorLisp.X86.readerMachineContext ⟨0,2⟩ semantic (.cell address) localEnvironment output result observations ∧
      FullImageEvalSourceFirmwareReturn image output before final limit (15904+sourceReserve+spareReserve) localEnvironment result ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch worldAfter finalCursor := by
  have boundary := fullCompile_initial_stack_boundary compiled data pre.dataSegment
  obtain ⟨middle,headEvents,headRun,headCore,headBios,headIP,headDI,headBound,headCommon,headBoundary,headSP,headWords,headQuiet,headData,headStub,headMemory,headKeyboard⟩ :=
    fullCompile_runtime_cond_entry_keyboard_bios_events worldBefore profiles haltProfile waitProfile compiled pre stub keyboard data boundary entry cell word platform quiet
  obtain ⟨final,clauseCount,tailEvents,finalCursor,tailRun,tailCore,tailBios,clauseSource,post,loaded,finalKeyboard⟩ :=
    child spareReserve middle keyboardCursor headCommon headStub headData headKeyboard headIP (by rw [headSP];exact upper) headDI headBound invariant
      platform {headQuiet with inputs:=rfl}
  have returnIP : final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by
    rw [post.returnIP,headSP];exact headWords _
  have returnSP : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 := by rw [post.returnSP,headSP]
  have callers (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bounded : offset.toNat+1<32768) :
      SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset :=
    (post.callerWords offset (by rw [headSP];exact above) bounded).trans (headWords offset)
  have bios : SectorLisp.X86.BiosExecution (7+clauseCount) before.bus.machine.arch final.bus.machine.arch worldBefore worldAfter observations := by
    simpa using SectorLisp.X86.bios_execution_append headBios tailBios
  exact ⟨final,clauseCount,_,finalCursor,RunControl.steps_trans headRun tailRun,fullImageGcArchitectureCore_steps_trans headCore tailCore,
    bios,SectorLisp.X86.bios_execution_observed bios,AssemblyConcrete.Eval.conditional cell clauseSource,
    ⟨⟨post.resultWord,post.resultBound,returnIP,returnSP,post.common,post.data,callers,
      {post.quiet with inputs:=post.quiet.inputs.trans headQuiet.inputs}⟩,post.firmware⟩,loaded,finalKeyboard⟩


end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_runtime_cond_child_resource_moving_keyboard_return_bios_events
