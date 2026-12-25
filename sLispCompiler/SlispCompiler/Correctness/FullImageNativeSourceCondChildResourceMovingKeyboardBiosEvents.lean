import SlispCompiler.Correctness.FullImageNativeSourceCondBoundaryKeyboardBiosEvents
import SlispCompiler.Correctness.FullImageEvconLocalResourceMovingKeyboardBiosGoal

/- Actual guard-success native COND with full resource Evcon, changing heaps
and arbitrary BIOS observations/worlds. Only the specific source Evcon child duty is explicit.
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

theorem fullCompile_native_source_cond_child_resource_moving_keyboard_return_bios_events
    (worldBefore worldAfter : SectorLisp.X86.BiosWorld)
    (_auxiliary : Bool) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic output : AssemblyConcrete.RuntimeEvalState} {observations : List SectorLisp.X86.BiosEvent}
    {policy : AssemblyConcrete.StackPolicy}
    {keyboardCursor : SectorLisp.X86.Word}
    {before : InputControl.State Memory} {node site limit spareReserve sourceReserve : Nat}
    {tail localEnvironment clauses result : Ptr} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (original : image.initialHeap.toList[node]?=some (.atom 18,tail))
    (_source : SectorLisp.X86.RuntimeEvconResourceBudget policy limit semantic clauses localEnvironment output result observations sourceReserve)
    (_observed : SectorLisp.X86.observeBiosEvents worldBefore observations=some worldAfter)
    (invariant : SectorLisp.X86.RuntimeRecursiveInvariant semantic)
    (child : FullImageEvconLocalResourceMovingKeyboardBiosGoal image limit environment profiles haltProfile waitProfile
      semantic output clauses localEnvironment result observations sourceReserve worldBefore worldAfter)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit (15904+sourceReserve+spareReserve) localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch worldBefore keyboardCursor)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (found : lookupLabel image.labels (1000+node)=.ok site)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site)
    (cell : AssemblyLisp.fetch semantic.eval (.cell node)=some (.atom 18,clauses))
    (clauseWord : SectorLisp.X86.encodePtr clauses=BitVec.ofNat 16 (pointerWord tail))
    (word : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.cell node))
    (platform : environment.platform=OperandBus.ramPlatform)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ reject final clauseCount events finalCursor,
      lookupLabel image.labels (10000+node)=.ok reject ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps (14+clauseCount) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (14+clauseCount) before.bus.machine.arch final.bus.machine.arch worldBefore worldAfter observations ∧
      SectorLisp.X86.observeBiosEvents worldBefore observations=some worldAfter ∧
      AssemblyConcrete.Eval SectorLisp.X86.readerMachineContext ⟨0,2⟩ semantic (.cell node) localEnvironment output result observations ∧
      FullImageEvalSourceFirmwareReturn image output before final limit (15904+sourceReserve+spareReserve) localEnvironment result ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch worldAfter finalCursor := by
  have boundary := fullCompile_initial_stack_boundary compiled data pre.dataSegment
  have reserveLower : 2≤(15904+sourceReserve+spareReserve) := by omega
  have restoredReserve : (15904+sourceReserve+spareReserve)-2+2=(15904+sourceReserve+spareReserve) := Nat.sub_add_cancel reserveLower
  have floor : 4098≤(before.bus.machine.arch.regs .sp).toNat := by have := pre.room.lower;omega
  obtain ⟨reject,middle,headEvents,rejectFound,headRun,headCore,headCPU,headBios,headIP,headDI,headAX,headSP,headSI,
      headCommon,headBoundary,headWords,headQuiet,headDataFrame,headStub,headKeyboard⟩ :=
    fullCompile_native_source_cond_boundary_entry_keyboard_bios_events (childReserve:=(15904+sourceReserve+spareReserve)-2) worldBefore profiles haltProfile waitProfile
      compiled nodeBound original pre stub keyboard floor (by omega) found entry quiet.queue quiet.cursor cell clauseWord word platform quiet.toNativeReady
  rw [restoredReserve] at headCommon
  have fields := SectorLisp.X86.assembly_fetch_words pre.representation.runtime.evaluation cell
  have clauseBound : SectorLisp.X86.PtrInHeap semantic.eval.data.next clauses := fields.1.2
  have middleUpper : (middle.bus.machine.arch.regs .sp).toNat+3<32768 := by rw [headSP];exact upper
  have fresh : FullImageGcRecursiveEventQuiet middle middle := {headQuiet with inputs:=rfl}
  obtain ⟨final,clauseCount,tailEvents,finalCursor,tailRun,tailCore,tailBios,clauseSource,post,loaded,finalKeyboard⟩ :=
    child spareReserve middle keyboardCursor headCommon headStub (headDataFrame data) headKeyboard headIP middleUpper headDI clauseBound invariant platform fresh
  have returnIP : final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by
    rw [post.returnIP,headSP];exact headWords _ (Nat.le_refl _) pre.room.upper
  have returnSP : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 := by rw [post.returnSP,headSP]
  have callers (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bounded : offset.toNat+1<32768) :
      SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset :=
    (post.callerWords offset (by rw [headSP];exact above) bounded).trans (headWords offset above bounded)
  have bios := SectorLisp.X86.bios_execution_append headBios tailBios
  exact ⟨reject,final,clauseCount,_,finalCursor,rejectFound,RunControl.steps_trans headRun tailRun,
    fullImageGcArchitectureCore_steps_trans headCore tailCore,bios,SectorLisp.X86.bios_execution_observed bios,
    AssemblyConcrete.Eval.conditional cell clauseSource,
    ⟨⟨post.resultWord,post.resultBound,returnIP,returnSP,post.common,post.data,callers,
      {post.quiet with inputs:=post.quiet.inputs.trans headQuiet.inputs}⟩,post.firmware⟩,loaded,finalKeyboard⟩


end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_native_source_cond_child_resource_moving_keyboard_return_bios_events
