import SlispCompiler.Correctness.FullImageTerminalNativeCallApplyGcEvents
import SlispCompiler.Correctness.FullImageTerminalGcReturnResources
import SlispCompiler.Correctness.FullImageTerminalSourceReturn
import SlispCompiler.Correctness.FullImageTerminalEvalIngressInterface
import SlispCompiler.Correctness.FullImageNativeApplicationEvlisPreludeChildMovingKeyboardBiosEvents
import SlispCompiler.Correctness.FullImageNativeApplicationMiddleKeyboardBiosEvents
import SlispCompiler.Correctness.FullImageNativeCallApplyChildResourceGcMovingKeyboardReturnBiosEvents
import SlispCompiler.Correctness.FullCompileInitialPointerBounds
import SlispCompiler.Correctness.FullImageApplicationGcSourceInvariant
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
/- The actual native application from +37 through full Evlis, middle,
Apply, JMP448 and tight GC returns its original caller with the source-collected
result. The specific Evlis and Apply child duties remain explicit; no global Eval oracle
or successful machine history is assumed. Aided by Muse Spark and Codex. -/
theorem fullCompile_native_application_child_resource_source_moving_keyboard_bios_events_terminal
    (queued auxiliary : Bool)
    (worldBefore worldMiddle worldAfter : SectorLisp.X86.BiosWorld)
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {input argumentsOut current : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {node site limit spareReserve evlisReserve applyReserve sourceNext : Nat} {keyboardCursor : SectorLisp.X86.Word}
    {function arguments localEnvironment values result sourceRoot : Ptr} {sourceHeap : Heap}
    {firstEvents secondEvents : List SectorLisp.X86.BiosEvent}
    {policy : AssemblyConcrete.StackPolicy} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (original : image.initialHeap.toList[node]?=some (function,arguments))
    (found : lookupLabel image.labels (1000+node)=.ok site)
    (cell : AssemblyLisp.fetch input.eval (.cell node)=some (function,arguments))
    (sequenced : SectorLisp.X86.RuntimeEvlisResourceBudget policy limit input arguments localEnvironment argumentsOut values firstEvents evlisReserve)
    (_applied : SectorLisp.X86.RuntimeApplyResourceBudget policy limit argumentsOut function values localEnvironment current result secondEvents applyReserve)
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
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (site+37))
    (queue : before.bus.machine.prefetch.bytes=if queued then [0x52] else [])
    (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+37+(if queued then 1 else 0)))
    (oddQueued : queued=true → (site+37)%2=1)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final count events finalCursor,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps count before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution count before.bus.machine.arch final.bus.machine.arch worldBefore worldAfter (firstEvents++secondEvents) ∧
      AssemblyConcrete.Eval SectorLisp.X86.readerMachineContext ⟨0,2⟩ input (.cell node) localEnvironment
        (AssemblyConcrete.runtimeCollect current sourceHeap sourceNext) sourceRoot (firstEvents++secondEvents) ∧
      FullImageEvalSourceTerminalFirmwareReturn image (AssemblyConcrete.runtimeCollect current sourceHeap sourceNext) before final limit
        (15904+AssemblyConcrete.applicationStackReserve policy current result evlisReserve applyReserve+spareReserve) localEnvironment sourceRoot ∧ FullImageKeyboardEnvironment final.bus.machine.arch worldAfter finalCursor := by
  have notQuoteBool : (function==.atom 12)=false := by simp [notQuote]
  have notCondBool : (function==.atom 18)=false := by simp [notCond]
  have evlisCovered : 8+evlisReserve≤AssemblyConcrete.applicationStackReserve policy current result evlisReserve applyReserve := by
    unfold AssemblyConcrete.applicationStackReserve;omega
  have applyCovered : 6+applyReserve≤AssemblyConcrete.applicationStackReserve policy current result evlisReserve applyReserve := by
    unfold AssemblyConcrete.applicationStackReserve;omega
  have gcCovered : 4+policy.gcReserve current result≤AssemblyConcrete.applicationStackReserve policy current result evlisReserve applyReserve := by
    unfold AssemblyConcrete.applicationStackReserve;omega
  have pointers := (fullCompile_initialPointers_bounded compiled).2.2 _ _ (List.mem_of_getElem? original)
  have argumentBound := SectorLisp.X86.ptrInHeap_mono staticBound pointers.2
  obtain ⟨head,headCount,headEvents,headCursor,headRun,headCore,headBios,headSource,headIP,headSP,headAX,headBound,headCommon,headData,headBoundary,
    headWords,savedAX,savedCX,savedDX,headQuiet,headStub,headKeyboard⟩ :=
    fullCompile_native_application_evlis_prelude_child_moving_keyboard_bios_events
      (spareReserve:=AssemblyConcrete.applicationStackReserve policy current result evlisReserve applyReserve-(8+evlisReserve)+spareReserve)
      queued auxiliary worldBefore worldMiddle profiles haltProfile waitProfile compiled nodeBound original notQuoteBool notCondBool found
      sequenced firstObserved child invariant
      (by rw [show 15912+evlisReserve+(AssemblyConcrete.applicationStackReserve policy current result evlisReserve applyReserve-(8+evlisReserve)+spareReserve)=
        15904+AssemblyConcrete.applicationStackReserve policy current result evlisReserve applyReserve+spareReserve by omega];exact pre)
      stub keyboard data entry argumentBound staticBound queue next oddQueued platform ready
  have headNumber : (head.bus.machine.arch.regs .sp).toNat=(before.bus.machine.arch.regs .sp).toNat-6 := by
    rw [headSP];exact SectorLisp.X86.word_decrement_toNat _ 6 (by have := pre.room.lower;omega)
  obtain ⟨middle,middleEvents,middleRun,middleCore,middleBios,middleIP,middleSP,middleAX,middleSI,middleCommon,middleData,middleWords,
    middleQueue,middleCursor,middleReady,middleStub,middleKeyboard⟩ :=
    fullCompile_native_application_middle_keyboard_bios_events worldMiddle profiles haltProfile waitProfile compiled nodeBound original notQuoteBool notCondBool
      found headCommon headStub headKeyboard headData headIP (by rw [headNumber];have := pre.room.lower;have := pre.room.upper;omega)
      headQuiet.queue (by rw [headQuiet.cursor];exact headIP) platform {headQuiet.toNativeReady with inputs:=rfl}
  have middleStack : middle.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-4 := by
    rw [middleSP,headSP];simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have middleNumber : (middle.bus.machine.arch.regs .sp).toNat=(before.bus.machine.arch.regs .sp).toNat-4 := by
    rw [middleStack];exact SectorLisp.X86.word_decrement_toNat _ 4 (by have := pre.room.lower;omega)
  have argumentHeap := AssemblyConcrete.evlis_heap_invariant input.eval.data.next headSource invariant.valid
    (SectorLisp.X86.ptr_in_heap_old argumentBound) (SectorLisp.X86.ptr_in_heap_old pre.environmentBound) (Nat.le_refl _)
    (SectorLisp.X86.runtime_rep_atomic_below pre.representation.runtime)
  have argumentInvariant := SectorLisp.X86.runtime_recursive_invariant_transport (output:=argumentsOut) invariant argumentHeap.1
    (AssemblyConcrete.evlis_name_frame headSource).1 (AssemblyConcrete.evlis_atomic_fields headSource)
  have argumentStatic := Nat.le_trans staticBound argumentHeap.2.1.1
  have applyCommon := pre.atomic_decrement_four_environment middleCommon middleStack
    (show 4+(15906+applyReserve+(AssemblyConcrete.applicationStackReserve policy current result evlisReserve applyReserve-(6+applyReserve)+spareReserve))≤15904+AssemblyConcrete.applicationStackReserve policy current result evlisReserve applyReserve+spareReserve by omega)
    (AssemblyConcrete.evlis_atomic_fields headSource)
  let callQueued := decide ((site+49)%2=0)
  have callQueue : middle.bus.machine.prefetch.bytes=if callQueued then [0xe8] else [] := by simpa [callQueued] using middleQueue
  have callCursor : middle.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+52+(if callQueued then 1 else 0)) := by simpa [callQueued] using middleCursor
  have callOdd : callQueued=true → (site+52)%2=1 := by intro h;have := of_decide_eq_true h;omega
  have mark : SectorLisp.X86.loadWord middle.bus.machine.arch .ss (middle.bus.machine.arch.regs .sp)=SectorLisp.X86.encodeCell input.eval.data.next := by
    rw [middleSP]
    exact (middleWords _).trans (savedCX.trans pre.representation.runtime.evaluation.heap.frontier)
  have envOffset : middle.bus.machine.arch.regs .sp+2=head.bus.machine.arch.regs .sp+4 := by
    rw [middleSP];simp only [BitVec.add_assoc];rfl
  have env : SectorLisp.X86.loadWord middle.bus.machine.arch .ss (middle.bus.machine.arch.regs .sp+2)=SectorLisp.X86.encodePtr localEnvironment := by
    exact (middleWords _).trans (by rw [envOffset];exact savedDX.trans pre.environmentWord)
  have atomic : AssemblyLisp.AtomicFieldsBelow input.eval.data.next argumentsOut.eval := argumentHeap.2.2.2
  obtain ⟨gcBefore,final,prefixCount,gcSteps,bodyEvents,tree,finalCursor,bodyRun,bodyCore,bodyBios,sourceApply,represented,outValue,
    bodyBound,bodyAX,bodyIP,bodySP,bodyDX,bodyCommon,bodyData,bodyWords,bodyQuiet,gcIP,bodyStub,bodyKeyboard⟩ :=
    fullCompile_native_application_call334_child_resource_gc_moving_keyboard_return_bios_events_terminal callQueued
      worldMiddle worldAfter profiles haltProfile waitProfile compiled nodeBound original found notQuoteBool notCondBool applyChild
      applyCommon middleStub middleData middleKeyboard middleIP middleAX (middleSI.trans headAX)
      (SectorLisp.X86.ptrInHeap_mono (Nat.le_trans staticBound argumentHeap.2.1.1) pointers.1) headBound callQueue callCursor callOdd platform
      {middleReady with inputs:=rfl} argumentInvariant atomic pre.environmentBound argumentHeap.2.1.1 staticBound mark env
      (by rw [middleNumber];have := pre.room.lower;have := pre.room.upper;omega) sourceGc gcFits
      (by have := gcCovered;omega) gcCapacity
  have meaning : AssemblyConcrete.Eval SectorLisp.X86.readerMachineContext ⟨0,2⟩ input (.cell node) localEnvironment
      (AssemblyConcrete.runtimeCollect current sourceHeap sourceNext) sourceRoot (firstEvents++secondEvents) :=
    .application cell notQuote notCond headSource sourceApply sourceGc
  have stack : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 := by
    rw [bodySP,middleStack];simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have callerOffset : middle.bus.machine.arch.regs .sp+4=before.bus.machine.arch.regs .sp := by
    rw [middleStack];exact BitVec.sub_add_cancel _ _
  have caller : final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by
    rw [bodyIP,callerOffset];exact (middleWords _).trans (headWords _ (Nat.le_refl _) pre.room.upper)
  have callers (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bounded : offset.toNat+1<32768) :=
    (bodyWords offset (by rw [middleNumber];have := pre.room.lower;omega) bounded).trans ((middleWords offset).trans (headWords offset above bounded))
  have common := pre.source_eval_terminal_return meaning bodyCommon stack
  have bios := SectorLisp.X86.bios_execution_append headBios (SectorLisp.X86.bios_execution_append middleBios bodyBios)
  exact ⟨final,_,_,finalCursor,RunControl.steps_trans headRun (RunControl.steps_trans middleRun bodyRun),
    fullImageGcArchitectureCore_steps_trans headCore (fullImageGcArchitectureCore_steps_trans middleCore bodyCore),
    by simpa using bios,meaning,⟨⟨bodyAX,bodyBound,caller,stack,common,bodyData,callers,
      {bodyQuiet with inputs:=bodyQuiet.inputs.trans (middleReady.inputs.trans headQuiet.inputs)}⟩,bodyStub⟩,bodyKeyboard⟩
end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_native_application_child_resource_source_moving_keyboard_bios_events_terminal
