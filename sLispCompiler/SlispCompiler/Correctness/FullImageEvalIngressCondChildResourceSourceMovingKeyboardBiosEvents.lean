import SlispCompiler.Correctness.FullImageEvalIngressCondEntryKeyboardBiosEvents
import SlispCompiler.Correctness.FullImageEvconLocalResourceMovingKeyboardBiosGoal
import SlispCompiler.Correctness.FullImageCurrentDataFrame

/- Both actual dynamic COND Eval ingresses join full resource Evcon with changing
heap, arbitrary observations/worlds and the current caller contract.
Only the specific source Evcon child duty is assumed; the global Eval
implementation remains open. Aided by Muse Spark and Codex. -/
/- Moving-cursor adaptation: the actual Evcon child cursor is propagated
   through every original silent dispatch/guard prefix. Original source
   reserves, caller and firmware returns are unchanged.
   Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

theorem fullCompile_eval_ingress_dynamic_cond_child_resource_source_moving_keyboard_bios_events
    (ingress : FullImageEvalIngress) (worldBefore worldAfter : SectorLisp.X86.BiosWorld)
    (auxiliary : Bool) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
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
    (data : DataBytesLoaded image before.bus.machine.arch)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (ingress.offset image))
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (cell : AssemblyLisp.fetch semantic.eval (.cell address)=some (.atom 18,clauses))
    (expressionWord : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.cell address))
    (dynamic : image.initialHeap.size≤address) (bounded : address<8192)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final dispatchCount clauseCount events finalCursor,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps (ingress.guardCount+dispatchCount+13+clauseCount) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (ingress.guardCount+dispatchCount+13+clauseCount) before.bus.machine.arch final.bus.machine.arch worldBefore worldAfter observations ∧
      AssemblyConcrete.Eval SectorLisp.X86.readerMachineContext ⟨0,2⟩ semantic (.cell address) localEnvironment output result observations ∧
      FullImageEvalSourceFirmwareReturn image output before final limit (15904+sourceReserve+spareReserve) localEnvironment result ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch worldAfter finalCursor := by
  have boundary := fullCompile_initial_stack_boundary compiled data pre.dataSegment
  have parentReserve : 15904≤15904+sourceReserve+spareReserve := by omega
  obtain ⟨middle,dispatchCount,headEvents,headRun,headCore,headBios,headObserved,headIP,operatorWord,operatorBound,clausesWord,
    clausesBound,zero,common,headBoundary,sp,words,headQuiet,headData,headStub,headMemory,headKeyboard⟩ :=
    fullCompile_eval_ingress_dynamic_cond_entry_keyboard_bios_events ingress worldBefore auxiliary profiles haltProfile waitProfile compiled pre stub keyboard data boundary entry
      parentReserve cell expressionWord dynamic bounded platform quiet
  have middleUpper : (middle.bus.machine.arch.regs .sp).toNat+3<32768 := by rw [sp];exact upper
  have fresh : FullImageGcRecursiveEventQuiet middle middle := {headQuiet with inputs:=rfl}
  obtain ⟨final,clauseCount,clauseEvents,finalCursor,clauseRun,clauseCore,clauseBios,clauseSource,post,loaded,finalKeyboard⟩ :=
    child spareReserve middle keyboardCursor common headStub headData headKeyboard headIP middleUpper clausesWord clausesBound invariant platform fresh
  have returnIP : final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by
    rw [post.returnIP,sp];exact words _
  have returnSP : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 := by rw [post.returnSP,sp]
  have callers (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bounded : offset.toNat+1<32768) :
      SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset :=
    (post.callerWords offset (by rw [sp];exact above) bounded).trans (words offset)
  have bios : SectorLisp.X86.BiosExecution (ingress.guardCount+dispatchCount+13+clauseCount) before.bus.machine.arch final.bus.machine.arch worldBefore worldAfter observations := by
    simpa using SectorLisp.X86.bios_execution_append headBios clauseBios
  exact ⟨final,dispatchCount,clauseCount,_,finalCursor,RunControl.steps_trans headRun clauseRun,fullImageGcArchitectureCore_steps_trans headCore clauseCore,
    bios,AssemblyConcrete.Eval.conditional cell clauseSource,
    ⟨⟨post.resultWord,post.resultBound,returnIP,returnSP,post.common,post.data,callers,
      {post.quiet with inputs:=post.quiet.inputs.trans headQuiet.inputs}⟩,post.firmware⟩,loaded,finalKeyboard⟩



end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_eval_ingress_dynamic_cond_child_resource_source_moving_keyboard_bios_events
