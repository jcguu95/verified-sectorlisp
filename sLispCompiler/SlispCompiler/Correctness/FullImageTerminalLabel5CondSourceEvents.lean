import SlispCompiler.Correctness.FullImageTerminalRuntimeCondSourceEvents
import SlispCompiler.Correctness.FullImageTerminalEvconInterface
import SlispCompiler.Correctness.FullImageCompileLabel5ExecutionLiveBiosEvents
import SlispCompiler.Correctness.FullImageLabel5SourceSelection
import SlispCompiler.Correctness.FullImageRuntimeCondChildResourceMovingKeyboardBiosEvents
/- Moving-cursor adaptation: the actual Evcon child cursor is propagated
   through every original silent dispatch/guard prefix. Original source
   reserves, caller and firmware returns are unchanged.
   Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
/- Actual negative-cell fallback constructs the COND source return under its
specific Evcon child duty. Aided by Muse Spark and Codex. -/
theorem fullCompile_label5_cond_child_resource_source_moving_keyboard_bios_events_terminal
    (worldBefore worldAfter : SectorLisp.X86.BiosWorld)
    (auxiliary : Bool) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic output : AssemblyConcrete.RuntimeEvalState} {observations : List SectorLisp.X86.BiosEvent}
    {policy : AssemblyConcrete.StackPolicy}
    {keyboardCursor : SectorLisp.X86.Word}
    {before : InputControl.State Memory} {node site limit spareReserve sourceReserve : Nat}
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
    (found : lookupLabel image.labels 5=.ok site)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site)
    (cell : AssemblyLisp.fetch semantic.eval (.cell node)=some (.atom 18,clauses))
    (word : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.cell node))
    (bounded : node<8192)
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
  obtain ⟨equalTarget,notSignTarget,equalFound,notSignFound,runtimeFound,routed,routeEvents,routeRun,routeCore,routeBios,
    routeArch,routeCommon,routeWords,routeQuiet⟩ :=
    fullCompile_label5_execution_live_bios_events worldBefore auxiliary profiles haltProfile waitProfile pre compiled found entry quiet.queue
      (quiet.cursor.trans entry) platform quiet.toNativeReady
  have number : 32768+4*node<65536 := by omega
  have negative : 32768≤(before.bus.machine.arch.regs .ax).toNat := by
    rw [word];simp [SectorLisp.X86.encodePtr,SectorLisp.X86.encodeCell,BitVec.toNat_ofNat,Nat.mod_eq_of_lt number]
  have nonzero : before.bus.machine.arch.regs .ax≠BitVec.ofNat 16 0 := by
    intro same;have value := congrArg BitVec.toNat same;simp only [BitVec.toNat_ofNat] at value;omega
  obtain ⟨target,count⟩ := fullImage_label5_test_source_selection before.bus.machine.arch auxiliary equalTarget notSignTarget
  simp only [nonzero,negative,ite_false,ite_true] at target count
  rw [target] at routeArch
  rw [count] at routeCore routeBios
  have routeIP : routed.bus.machine.arch.ip=415 := by rw [routeArch];rfl
  have routeWord : routed.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.cell node) := by rw [routeArch];exact word
  have routeSP : routed.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := by rw [routeArch];rfl
  have routeMemory : routed.bus.machine.arch.memory=before.bus.machine.arch.memory := by rw [routeArch];rfl
  have routeData : DataBytesLoaded image routed.bus.machine.arch := by intro i byte found;rw [routeMemory];exact data i byte found
  obtain ⟨final,clauseCount,tailEvents,finalCursor,tailRun,tailCore,tailBios,tailObserved,meaning,post,loaded,finalKeyboard⟩ :=
    fullCompile_runtime_cond_child_resource_moving_keyboard_return_bios_events_terminal worldBefore worldAfter auxiliary profiles haltProfile waitProfile
      compiled source observed invariant child routeCommon (stub.memory_frame routeMemory) (keyboard.memory_frame routeMemory) routeData routeIP cell routeWord platform {routeQuiet with inputs:=rfl}
  have caller : final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by
    rw [post.returnIP,routeSP];exact routeWords _
  have stack : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 := by rw [post.returnSP,routeSP]
  exact ⟨final,_,_,finalCursor,RunControl.steps_trans routeRun tailRun,fullImageGcArchitectureCore_steps_trans routeCore tailCore,
    by simpa using SectorLisp.X86.bios_execution_append routeBios tailBios,tailObserved,meaning,
    ⟨⟨post.resultWord,post.resultBound,caller,stack,post.common,post.data,
      fun offset above bounded => (post.callerWords offset (by rw [routeSP];exact above) bounded).trans (routeWords offset),
      {post.quiet with inputs:=post.quiet.inputs.trans routeQuiet.inputs}⟩,post.firmware⟩,loaded,finalKeyboard⟩
end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_label5_cond_child_resource_source_moving_keyboard_bios_events_terminal
