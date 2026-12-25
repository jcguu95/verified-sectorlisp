import SlispCompiler.Correctness.FullImageEvlisLocalResourceMovingKeyboardBiosGoal
import SlispCompiler.Correctness.FullImageEvlisSourceHeadTailLocalResourceMovingKeyboardBiosEvents
import SlispCompiler.Correctness.FullImageNativeCons14KeyboardBiosEvents
import SlispCompiler.Correctness.FullImageEvlisConsChildResourceFirmwareBiosGoal
import SlispCompiler.Correctness.FullImageSourceFrontier
import SlispCompiler.Correctness.FullImageConcreteSourceWorldObserved
import SlispCompiler.Correctness.FullImageReaderCompilerFootprintInvariant
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
/- Actual Evlis cons composes its specific source Eval head and Evlis tail
induction hypotheses. No global Eval correctness premise is needed here.
Aided by Muse Spark and Codex. -/
theorem fullCompile_padded_evlis_cons_compiler_source_moving_keyboard_bios_goal
    {text : String} {image : Image} {policy : AssemblyConcrete.StackPolicy} {limit headReserve tailReserve : Nat}
    {environment : InterruptLifecycle.Environment Memory} {profiles : ExecutionData.Profiles}
    {haltProfile : InputControl.HaltTrapProfile} {waitProfile : InputControl.WaitResumeProfile}
    (auxiliary : Bool) (compiled : Full.compile text=.ok image)
    {semantic headOutput middle : AssemblyConcrete.RuntimeEvalState}
    {items expression tail localEnvironment headValue tailValue : Ptr}
    {headEvents tailObservations : List SectorLisp.X86.BiosEvent}
    (nonNil : items≠.atom 0) (cell : AssemblyLisp.fetch semantic.eval items=some (expression,tail))
    (headBudget : SectorLisp.X86.RuntimeEvalPaddedResourceBudget policy limit semantic expression localEnvironment headOutput headValue headEvents headReserve)
    (tailBudget : SectorLisp.X86.RuntimeEvlisPaddedResourceBudget policy limit headOutput tail localEnvironment middle tailValue tailObservations tailReserve)
    (consCapacity : middle.eval.data.next+1<8192)
    (compilerNames : FullImageCompilerNameFrontier image semantic)
    (headIH : ∀ spare,SectorLisp.X86.RuntimeRecursiveInvariant semantic →
      FullImageSourceFrontier image semantic → FullImageCompilerNameFrontier image semantic →
      SectorLisp.X86.observeBiosEvents semantic.eval.world headEvents=some headOutput.eval.world →
      FullImageEvalIngressSourceMovingKeyboardBiosImplementation .patched image semantic headOutput expression localEnvironment headValue headEvents
        semantic.eval.world headOutput.eval.world limit (15904+headReserve+spare) environment profiles haltProfile waitProfile)
    (tailIH : FullImageCompilerNameFrontier image headOutput →
      SectorLisp.X86.observeBiosEvents headOutput.eval.world tailObservations=some middle.eval.world →
      FullImageEvlisLocalResourceMovingKeyboardBiosGoal image limit environment profiles haltProfile waitProfile
        headOutput middle tail localEnvironment tailValue tailObservations tailReserve headOutput.eval.world middle.eval.world) :
    FullImageEvlisLocalResourceMovingKeyboardBiosGoal image limit environment profiles haltProfile waitProfile semantic
      (AssemblyConcrete.runtimeAlloc middle headValue tailValue) items localEnvironment (.cell middle.eval.data.next)
      (headEvents++tailObservations) (AssemblyConcrete.evlisStackReserve headReserve tailReserve) semantic.eval.world middle.eval.world := by
  intro spareReserve before keyboardCursor pre stub data keyboard entry itemsWord itemsBound capacity staticBound invariant upper platform quiet
  have observedHead := fullImage_padded_eval_source_world_observed headBudget
  have observedTail := fullImage_padded_evlis_source_world_observed tailBudget
  have head := AssemblyConcrete.eval_stack_budget_erases (SectorLisp.X86.runtime_eval_resource_budget_erases (SectorLisp.X86.runtime_eval_padded_resource_budget_erases headBudget))
  have tailSource := AssemblyConcrete.evlis_stack_budget_erases (SectorLisp.X86.runtime_evlis_resource_budget_erases (SectorLisp.X86.runtime_evlis_padded_resource_budget_erases tailBudget))
  have fullSource := AssemblyConcrete.Evlis.cons nonNil cell head tailSource
  have inputHeadBound := (SectorLisp.X86.assembly_fetch_words pre.representation.runtime.evaluation cell).1.1
  have headHeap := AssemblyConcrete.eval_heap_invariant semantic.eval.data.next head invariant.valid
    (SectorLisp.X86.ptr_in_heap_old inputHeadBound) (SectorLisp.X86.ptr_in_heap_old pre.environmentBound) (Nat.le_refl _)
    (SectorLisp.X86.runtime_rep_atomic_below pre.representation.runtime)
  have headInvariant : SectorLisp.X86.RuntimeRecursiveInvariant headOutput :=
    SectorLisp.X86.runtime_recursive_invariant_transport invariant headHeap.1
      (AssemblyConcrete.eval_name_frame head).1 (AssemblyConcrete.eval_atomic_fields head)
  have implementation := headIH spareReserve invariant staticBound compilerNames observedHead
  have headCovered : 4+(15904+headReserve+spareReserve)≤15904+AssemblyConcrete.evlisStackReserve headReserve tailReserve+spareReserve := by
    unfold AssemblyConcrete.evlisStackReserve;omega
  have tailCovered : 4+(15904+tailReserve+spareReserve)≤15904+AssemblyConcrete.evlisStackReserve headReserve tailReserve+spareReserve := by
    unfold AssemblyConcrete.evlisStackReserve;omega
  obtain ⟨child,headCount,prefixEvents,childCursor,prefixRun,prefixCore,prefixBios,childIP,childDI,tailBound,childAX,headBound,childSP,returnWord,savedHead,childCommon,childData,childWords,childQuiet,childStub,childKeyboard⟩ :=
    fullCompile_evlis_source_head_tail_local_resource_moving_keyboard_bios_events
      (headReserve:=15904+headReserve+spareReserve) (childReserve:=15904+tailReserve+spareReserve)
      semantic.eval.world headOutput.eval.world SectorLisp.X86.readerMachineContext ⟨0,2⟩ auxiliary profiles haltProfile waitProfile compiled pre stub keyboard data entry
      headCovered tailCovered (by omega) (by omega) cell itemsWord itemsBound nonNil head invariant implementation platform quiet
  have stack : child.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-4 := by rw [childSP];simp only [BitVec.sub_sub];rfl
  have number : (child.bus.machine.arch.regs .sp).toNat=(before.bus.machine.arch.regs .sp).toNat-4 := by
    rw [stack];exact SectorLisp.X86.word_decrement_toNat _ 4 (by have := pre.room.lower;omega)
  have childUpper : (child.bus.machine.arch.regs .sp).toNat+3<32768 := by rw [number];have := pre.room.lower;omega
  have tailHeap := AssemblyConcrete.evlis_heap_invariant headOutput.eval.data.next tailSource headInvariant.valid
    (SectorLisp.X86.ptr_in_heap_old tailBound) (SectorLisp.X86.ptr_in_heap_old childCommon.environmentBound) (Nat.le_refl _)
    (SectorLisp.X86.runtime_rep_atomic_below childCommon.representation.runtime)
  have currentStatic : image.initialHeap.size≤headOutput.eval.data.next := Nat.le_trans staticBound headHeap.2.1.1
  have tailCapacity : middle.eval.data.next<8192 := by omega
  obtain ⟨returned,tailCount,tailEvents,tailCursor,tailRun,tailCore,tailBios,tailSemantic,tailReturn,tailData,tailKeyboard⟩ :=
    tailIH (compilerNames.eval head) observedTail spareReserve child childCursor childCommon childStub childData childKeyboard childIP childDI tailBound tailCapacity currentStatic
      headInvariant childUpper platform {childQuiet with inputs:=rfl}
  have headOutputBound : SectorLisp.X86.PtrInHeap middle.eval.data.next headValue :=
    SectorLisp.X86.ptrInHeap_mono tailHeap.2.1.1 headBound
  have ip : returned.bus.machine.arch.ip=239 := tailReturn.returnIP.trans returnWord
  have plus : (child.bus.machine.arch.regs .sp+2).toNat=(child.bus.machine.arch.regs .sp).toNat+2 := by
    simp only [BitVec.toNat_add,show (2 : Word).toNat=2 by rfl];rw [number];have := pre.room.lower;omega
  have returnedUpper : (returned.bus.machine.arch.regs .sp).toNat+3<32768 := by rw [tailReturn.returnSP,plus,number];have := pre.room.lower;omega
  have saved : SectorLisp.X86.loadWord returned.bus.machine.arch .ss (returned.bus.machine.arch.regs .sp)=SectorLisp.X86.encodePtr headValue := by
    rw [tailReturn.returnSP]
    exact (tailReturn.callerWords _ (by rw [plus];omega) (by rw [plus,number];have := pre.room.lower;omega)).trans savedHead
  obtain ⟨popEvent,popRun,popCore,popBios,popCommon,popData,popWords,popQuiet⟩ :=
    fullCompile_evlis_cons_pop_bios_events middle.eval.world profiles haltProfile waitProfile compiled tailReturn.common tailData ip returnedUpper platform {tailReturn.quiet with inputs:=rfl}
  let popped := fullImageFreshPopDiReturned profiles returned
  have popSP : popped.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := by
    change returned.bus.machine.arch.regs .sp+2=before.bus.machine.arch.regs .sp
    rw [tailReturn.returnSP,stack];simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have popIP : popped.bus.machine.arch.ip=240 := by change returned.bus.machine.arch.ip+1=240;rw [ip];rfl
  have popDI : popped.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr headValue := saved
  have popAX : popped.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr tailValue := tailReturn.resultWord
  have restored := pre.atomic_same_sp popCommon popSP
    ((AssemblyConcrete.evlis_atomic_fields tailSource).trans (AssemblyConcrete.eval_atomic_fields head))
  have popStub : FullImageTeletypeStubLoaded popped.bus.machine.arch := tailReturn.firmware.memory_frame (by rfl)
  have popKeyboard := tailKeyboard.memory_frame (show popped.bus.machine.arch.memory=returned.bus.machine.arch.memory by rfl)
  obtain ⟨final,lastEvents,lastRun,lastCore,lastBios,lastCommon,lastIP,lastAX,lastDI,lastSI,lastSP,lastData,lastWords,lastQuiet,lastFrame,lastStub,lastKeyboard⟩ :=
    fullCompile_native_cons14_keyboard_bios_events (before:=popped) middle.eval.world profiles haltProfile waitProfile compiled restored popStub popKeyboard popData popIP
      (by omega) capacity (Nat.le_trans currentStatic tailHeap.2.1.1) popDI popAX headOutputBound tailReturn.resultBound (by rw [popSP];exact upper) platform {popQuiet with inputs:=rfl}
  have outIP : final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by
    rw [lastIP,popSP]
    exact (popWords _).trans ((tailReturn.callerWords _ (by rw [number];omega) pre.room.upper).trans (childWords _ (Nat.le_refl _) pre.room.upper))
  have outSP : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 := by rw [lastSP,popSP]
  have callers (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bounded : offset.toNat+1<32768) :=
    (lastWords offset bounded).trans ((popWords offset).trans ((tailReturn.callerWords offset (by rw [number];omega) bounded).trans (childWords offset above bounded)))
  have core : SectorLisp.X86.ArchitectureCore.Steps (23+headCount+tailCount) before.bus.machine.arch final.bus.machine.arch := by
    have joined := fullImageGcArchitectureCore_steps_trans prefixCore (fullImageGcArchitectureCore_steps_trans tailCore (fullImageGcArchitectureCore_steps_trans (.succ popCore (.zero _)) lastCore))
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using joined
  have bios : SectorLisp.X86.BiosExecution (23+headCount+tailCount) before.bus.machine.arch final.bus.machine.arch semantic.eval.world middle.eval.world (headEvents++tailObservations) := by
    have joined := SectorLisp.X86.bios_execution_append prefixBios (SectorLisp.X86.bios_execution_append tailBios (SectorLisp.X86.bios_execution_append popBios lastBios))
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using joined
  have restoredReturn := pre.source_evlis_return fullSource lastCommon outSP upper
  have boundary := fullCompile_initial_stack_boundary compiled lastData restoredReturn.dataSegment
  have resultBound : SectorLisp.X86.PtrInHeap (AssemblyConcrete.runtimeAlloc middle headValue tailValue).eval.data.next (.cell middle.eval.data.next) := by
    change _<_+1;omega
  exact ⟨final,23+headCount+tailCount,_,tailCursor,RunControl.steps_trans prefixRun (RunControl.steps_trans tailRun (RunControl.steps_trans (.next popRun (.refl _)) lastRun)),core,bios,fullSource,
    ⟨⟨lastAX,resultBound,outIP,outSP,restoredReturn,boundary,callers,
      {lastQuiet with inputs:=lastQuiet.inputs.trans (popQuiet.inputs.trans (tailReturn.quiet.inputs.trans childQuiet.inputs))}⟩,lastStub⟩,lastData,lastKeyboard⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_padded_evlis_cons_compiler_source_moving_keyboard_bios_goal
