import SlispCompiler.Correctness.FullImageTerminalSourceReturn
import SlispCompiler.Correctness.FullImageTerminalRuntimeApplyGcRepresentationEvents
import SlispCompiler.Correctness.FullImageConcreteSourceWorldObserved
import SlispCompiler.Correctness.FullImageSourceEnvironmentResources
import SlispCompiler.Correctness.FullImageApplicationQueuedChildResourceEvlisMovingKeyboardBiosEvents
import SlispCompiler.Correctness.FullImageRuntimeApplyGcMovingKeyboardRepresentationBiosEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 2000000
/- Actual queued429 application composes its specific Evlis and Apply334
source children with tight GC at the original applicationStackReserve.
No global evaluator implementation is an input. Aided by Muse Spark and Codex. -/
theorem fullCompile_padded_runtime_application_compiler_source_moving_terminal_keyboard_bios_events
    (auxiliary : Bool)
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {input argumentsOut current : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {headerStart : SectorLisp.X86.State}
    {keyboardCursor : SectorLisp.X86.Word} {node limit spareReserve evlisReserve applyReserve sourceNext : Nat}
    {function arguments localEnvironment values result sourceRoot : Ptr} {sourceHeap : Heap}
    {firstEvents secondEvents : List SectorLisp.X86.BiosEvent}
    {policy : AssemblyConcrete.StackPolicy} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (cell : AssemblyLisp.fetch input.eval (.cell node)=some (function,arguments))
    (sequenced : SectorLisp.X86.RuntimeEvlisPaddedResourceBudget policy limit input arguments localEnvironment argumentsOut values firstEvents evlisReserve)
    (applied : SectorLisp.X86.RuntimeApplyPaddedResourceBudget policy limit argumentsOut function values localEnvironment current result secondEvents applyReserve)
    (notQuote : function≠.atom 12) (notCond : function≠.atom 18)
    (sourceGc : AssemblyLisp.CarFirstHeapCollect input.eval.data.next current.eval.data.heap current.eval.data.next result sourceHeap sourceNext sourceRoot)
    (gcFits : AssemblyConcrete.GcStackFits policy current result)
    (gcCapacity : ∀ tree,Represents current.eval.data.heap result tree → current.eval.data.next+tree.cells<8192)
    (compilerNames : FullImageCompilerNameFrontier image input)
    (child : FullImageCompilerNameFrontier image input →
      SectorLisp.X86.observeBiosEvents input.eval.world firstEvents=some argumentsOut.eval.world →
      FullImageEvlisLocalResourceMovingKeyboardBiosGoal image limit environment profiles haltProfile waitProfile
      input argumentsOut arguments localEnvironment values firstEvents evlisReserve input.eval.world argumentsOut.eval.world)
    (applyChild : FullImageCompilerNameFrontier image argumentsOut →
      SectorLisp.X86.observeBiosEvents argumentsOut.eval.world secondEvents=some current.eval.world →
      FullImageApplyLocalResourceMovingKeyboardBiosGoal image limit environment profiles haltProfile waitProfile
      argumentsOut current function values localEnvironment result secondEvents applyReserve argumentsOut.eval.world current.eval.world)
    (staticBound : image.initialHeap.size≤input.eval.data.next) (invariant : SectorLisp.X86.RuntimeRecursiveInvariant input)
    (pre : FullImageCallPre image input before.bus.machine.arch limit
      (15904+AssemblyConcrete.applicationStackReserve policy current result evlisReserve applyReserve+spareReserve) localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch input.eval.world keyboardCursor)
    (application : FullImageEvalApplicationEntryPost image input.eval headerStart before.bus.machine.arch function arguments)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (platform : environment.platform=OperandBus.ramPlatform)
    (quiet : FullImagePairlisQueuedQuiet before before 0x52 429 430) :
    ∃ final count events finalCursor,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps count before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution count before.bus.machine.arch final.bus.machine.arch input.eval.world current.eval.world (firstEvents++secondEvents) ∧
      AssemblyConcrete.Eval SectorLisp.X86.readerMachineContext ⟨0,2⟩ input (.cell node) localEnvironment
        (AssemblyConcrete.runtimeCollect current sourceHeap sourceNext) sourceRoot (firstEvents++secondEvents) ∧
      FullImageEvalSourceTerminalFirmwareReturn image (AssemblyConcrete.runtimeCollect current sourceHeap sourceNext) before final limit
        (15904+AssemblyConcrete.applicationStackReserve policy current result evlisReserve applyReserve+spareReserve) localEnvironment sourceRoot ∧
      FullImageKeyboardEnvironment final.bus.machine.arch current.eval.world finalCursor ∧
      final.bus.machine.arch.regs .dx=SectorLisp.X86.encodePtr localEnvironment ∧
      FullImageCompilerNameFrontier image (AssemblyConcrete.runtimeCollect current sourceHeap sourceNext) ∧
      SectorLisp.X86.RuntimeRecursiveInvariant (AssemblyConcrete.runtimeCollect current sourceHeap sourceNext) ∧
      (∃ value,Represents current.eval.data.heap result value ∧ Represents sourceHeap sourceRoot value) := by
  have stackUpper := pre.room.upper
  have sourceEvlis := SectorLisp.X86.runtime_evlis_padded_resource_budget_erases sequenced
  have firstObserved := fullImage_padded_evlis_source_world_observed sequenced
  have secondObserved := fullImage_padded_apply_source_world_observed applied
  have sourceMeaning := AssemblyConcrete.evlis_stack_budget_erases (SectorLisp.X86.runtime_evlis_resource_budget_erases sourceEvlis)
  have argumentsNames := compilerNames.evlis sourceMeaning
  have evlisChild := child compilerNames firstObserved
  have actualApplyChild := applyChild argumentsNames secondObserved
  have evlisCovered : 8+evlisReserve≤AssemblyConcrete.applicationStackReserve policy current result evlisReserve applyReserve := by
    unfold AssemblyConcrete.applicationStackReserve;omega
  have applyCovered : 6+applyReserve≤AssemblyConcrete.applicationStackReserve policy current result evlisReserve applyReserve := by
    unfold AssemblyConcrete.applicationStackReserve;omega
  have gcCovered : 4+policy.gcReserve current result≤AssemblyConcrete.applicationStackReserve policy current result evlisReserve applyReserve := by
    unfold AssemblyConcrete.applicationStackReserve;omega
  have capacity := fullImage_evlis_resource_output_capacity sourceEvlis pre.representation.runtime.evaluation.heap.capacity
  obtain ⟨head,headCount,headEvents,headCursor,headRun,headCore,headBios,headSource,headIP,headAX,headBound,headSP,
    savedFunction,savedMark,savedEnvironment,headCommon,headData,headWords,headQuiet,headStub,headKeyboard⟩ :=
    fullCompile_application_queued_child_resource_evlis_moving_keyboard_bios_events
      (spareReserve:=AssemblyConcrete.applicationStackReserve policy current result evlisReserve applyReserve-(8+evlisReserve)+spareReserve)
      auxiliary profiles haltProfile waitProfile compiled
      (by rw [show 15912+evlisReserve+(AssemblyConcrete.applicationStackReserve policy current result evlisReserve applyReserve-(8+evlisReserve)+spareReserve)=
        15904+AssemblyConcrete.applicationStackReserve policy current result evlisReserve applyReserve+spareReserve by omega];exact pre)
      stub keyboard application sourceEvlis firstObserved data capacity staticBound invariant evlisChild platform quiet
  have headNumber : (head.bus.machine.arch.regs .sp).toNat=(before.bus.machine.arch.regs .sp).toNat-6 := by
    rw [headSP];exact SectorLisp.X86.word_decrement_toNat _ 6 (by have := pre.room.lower;omega)
  have applyCommon := pre.atomic_decrement_six headCommon headSP
    (show 6+(15904+applyReserve+(AssemblyConcrete.applicationStackReserve policy current result evlisReserve applyReserve-(6+applyReserve)+spareReserve))≤
      15904+AssemblyConcrete.applicationStackReserve policy current result evlisReserve applyReserve+spareReserve by omega)
    (AssemblyConcrete.evlis_atomic_fields headSource)
  have functionWord : SectorLisp.X86.loadWord head.bus.machine.arch .ss (head.bus.machine.arch.regs .sp)=SectorLisp.X86.encodePtr function := by
    rw [headSP];simpa only [BitVec.sub_sub,show (2 : Word)+2+2=6 by rfl] using savedFunction
  have markOffset : head.bus.machine.arch.regs .sp+2=before.bus.machine.arch.regs .sp-2-2 := by
    rw [headSP];simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have envOffset : head.bus.machine.arch.regs .sp+4=before.bus.machine.arch.regs .sp-2 := by
    rw [headSP];simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have argumentHeap := AssemblyConcrete.evlis_heap_invariant input.eval.data.next headSource invariant.valid
    (SectorLisp.X86.ptr_in_heap_old application.argumentBound) (SectorLisp.X86.ptr_in_heap_old pre.environmentBound) (Nat.le_refl _)
    (SectorLisp.X86.runtime_rep_atomic_below pre.representation.runtime)
  have argumentInvariant := SectorLisp.X86.runtime_recursive_invariant_transport (output:=argumentsOut) invariant argumentHeap.1
    (AssemblyConcrete.evlis_name_frame headSource).1 (AssemblyConcrete.evlis_atomic_fields headSource)
  obtain ⟨final,printCount,gcSteps,bodyEvents,finalCursor,bodyRun,bodyCore,bodyBios,sourceApply,bodyBound,bodyAX,bodyIP,bodySP,bodyDX,
    bodyCommon,bodyData,bodyStub,bodyWords,bodyQuiet,bodyKeyboard,bodyNames,bodyInvariant,bodyValue⟩ :=
    fullCompile_runtime_apply_gc_moving_terminal_keyboard_representation_bios_events
      argumentsOut.eval.world current.eval.world profiles haltProfile waitProfile compiled argumentsNames actualApplyChild
      applyCommon headStub headData headKeyboard headIP functionWord headAX
      (SectorLisp.X86.ptrInHeap_mono argumentHeap.2.1.1 application.functionBound) headBound
      (by rw [markOffset];exact savedMark) (by rw [envOffset];exact savedEnvironment)
      (by rw [headNumber];have := pre.room.lower;omega) platform {headQuiet with inputs:=rfl}
      argumentInvariant argumentHeap.2.2.2 pre.environmentBound argumentHeap.2.1.1 staticBound sourceGc gcFits
      (by have := gcCovered;omega) gcCapacity
  have meaning : AssemblyConcrete.Eval SectorLisp.X86.readerMachineContext ⟨0,2⟩ input (.cell node) localEnvironment
      (AssemblyConcrete.runtimeCollect current sourceHeap sourceNext) sourceRoot (firstEvents++secondEvents) :=
    .application cell notQuote notCond headSource sourceApply sourceGc
  have stack : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 := by
    rw [bodySP,headSP];simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have callerOffset : head.bus.machine.arch.regs .sp+6=before.bus.machine.arch.regs .sp := by
    rw [headSP];exact BitVec.sub_add_cancel _ _
  have caller : final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by
    rw [bodyIP,callerOffset];exact headWords _ (Nat.le_refl _) pre.room.upper
  have callers (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bounded : offset.toNat+1<32768) :=
    (bodyWords offset (by rw [headNumber];have := pre.room.lower;omega) bounded).trans (headWords offset above bounded)
  have common := pre.source_eval_terminal_return meaning bodyCommon stack
  have bios := SectorLisp.X86.bios_execution_append headBios bodyBios
  exact ⟨final,_,_,finalCursor,RunControl.steps_trans headRun bodyRun,fullImageGcArchitectureCore_steps_trans headCore bodyCore,
    by simpa using bios,meaning,⟨⟨bodyAX,bodyBound,caller,stack,common,bodyData,callers,
      {bodyQuiet with inputs:=bodyQuiet.inputs.trans headQuiet.inputs}⟩,bodyStub⟩,bodyKeyboard,bodyDX,bodyNames,bodyInvariant,bodyValue⟩
end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_padded_runtime_application_compiler_source_moving_terminal_keyboard_bios_events
