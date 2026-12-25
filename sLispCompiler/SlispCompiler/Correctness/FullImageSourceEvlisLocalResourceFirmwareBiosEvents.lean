import SlispCompiler.Correctness.FullImageEvlisSourceHeadTailLocalResourceFirmwareBiosEvents
import SlispCompiler.Correctness.FullImageEvlisNilFirmwareBiosEvents
import SlispCompiler.Correctness.FullImageNativeCons14FirmwareBiosEvents
import SlispCompiler.Correctness.FullImageSourceEvlisResourceComplete
import SlispCompiler.Correctness.FullImageEvlisSourceHeadTailLocalResourceBiosEvents
import SlispCompiler.Correctness.FullImageEvalLocalResourceBiosInterface
import SlispCompiler.Correctness.FullImageSourceEvlisLiveBiosEvents

/- Direct induction on the full source resource relation constructs actual
Evlis calls, allocations, BIOS observations and original caller return.
Loaded BIOS bytes are proved at each actual prefix/tail/allocation endpoint.
The source-local mutual Eval firmware duty remains explicit and open.
Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

def FullImageEvlisLocalResourceFirmwareBiosGoal (image : Image) (limit : Nat)
    (environment : InterruptLifecycle.Environment Memory) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (semantic output : AssemblyConcrete.RuntimeEvalState) (items localEnvironment value : Ptr)
    (observations : List SectorLisp.X86.BiosEvent) (reserve : Nat)
    (worldBefore worldAfter : SectorLisp.X86.BiosWorld) : Prop :=
  ∀ (spareReserve : Nat) (before : InputControl.State Memory),
    FullImageCallPre image semantic before.bus.machine.arch limit (15904+reserve+spareReserve) localEnvironment →
    FullImageTeletypeStubLoaded before.bus.machine.arch →
    DataBytesLoaded image before.bus.machine.arch → before.bus.machine.arch.ip=223 →
    before.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr items →
    SectorLisp.X86.PtrInHeap semantic.eval.data.next items → output.eval.data.next<8192 →
    image.initialHeap.size≤semantic.eval.data.next → SectorLisp.X86.RuntimeRecursiveInvariant semantic →
    (before.bus.machine.arch.regs .sp).toNat+3<32768 → environment.platform=OperandBus.ramPlatform →
    FullImageGcRecursiveEventQuiet before before →
    ∃ final count events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps count before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution count before.bus.machine.arch final.bus.machine.arch worldBefore worldAfter observations ∧
      AssemblyConcrete.Evlis SectorLisp.X86.readerMachineContext ⟨0,2⟩ semantic items localEnvironment output value observations ∧
      FullImageEvalSourceLiveFirmwareReturn image output before final limit (15904+reserve+spareReserve) localEnvironment value ∧
      DataBytesLoaded image final.bus.machine.arch

theorem fullCompile_source_evlis_local_resource_firmware_bios_events
    {text : String} {image : Image} {policy : AssemblyConcrete.StackPolicy} {limit : Nat}
    {environment : InterruptLifecycle.Environment Memory} {profiles : ExecutionData.Profiles}
    {haltProfile : InputControl.HaltTrapProfile} {waitProfile : InputControl.WaitResumeProfile}
    (auxiliary : Bool) (compiled : Full.compile text=.ok image)
    (evals : FullImageEvalLocalResourceFirmwareBiosRefine image policy limit environment profiles haltProfile waitProfile)
    {input output : AssemblyConcrete.RuntimeEvalState} {items localEnvironment value : Ptr}
    {observations : List SectorLisp.X86.BiosEvent} {reserve : Nat}
    {worldBefore worldAfter : SectorLisp.X86.BiosWorld}
    (source : SectorLisp.X86.RuntimeEvlisResourceBudget policy limit input items localEnvironment output value observations reserve)
    (observed : SectorLisp.X86.observeBiosEvents worldBefore observations=some worldAfter) :
    FullImageEvlisLocalResourceFirmwareBiosGoal image limit environment profiles haltProfile waitProfile
      input output items localEnvironment value observations reserve worldBefore worldAfter := by
  refine SectorLisp.X86.RuntimeEvlisResourceBudget.rec
    (motive_1 := fun _ _ _ _ _ _ _ _ => True)
    (motive_2 := fun st arguments environment out result events reserve _ =>
      ∀ world after, SectorLisp.X86.observeBiosEvents world events=some after →
        FullImageEvlisLocalResourceFirmwareBiosGoal image limit ‹InterruptLifecycle.Environment Memory› profiles haltProfile waitProfile
          st out arguments environment result events reserve world after)
    (motive_3 := fun _ _ _ _ _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ _ _ _ _ => True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source worldBefore worldAfter observed
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intro semantic localEnvironment world after observed spareReserve before pre stub data entry itemsWord itemsBound capacity staticBound invariant upper platform quiet
    have same : world=after := Option.some.inj observed
    subst after
    obtain ⟨final,events,run,core,bios,arch,source,ax,ip,sp,common,loaded,words,resumed,returnedStub⟩ :=
      fullCompile_evlis_nil4_firmware_bios_events (readerContext:=SectorLisp.X86.readerMachineContext) (printContext:=⟨0,2⟩)
        world auxiliary profiles haltProfile waitProfile compiled pre stub data entry itemsWord upper platform quiet
    have restored := pre.source_evlis_return source common sp upper
    have boundary := fullCompile_initial_stack_boundary compiled loaded restored.dataSegment
    exact ⟨final,4,events,run,core,bios,source,
      ⟨⟨ax,(by change 0<32768;decide),ip,sp,restored,boundary,fun offset above bounded => words offset,resumed⟩,returnedStub⟩,loaded⟩
  · intro semantic headOutput middle items expression tail localEnvironment headValue tailValue headEvents tailObservations headReserve tailReserve
      nonNil cell headBudget tailBudget consCapacity headIH tailIH worldBefore worldAfter observed
      spareReserve before pre stub data entry itemsWord itemsBound capacity staticBound invariant upper platform quiet
    obtain ⟨worldMiddle,observedHead,observedTail⟩ := fullImage_observe_bios_events_append_split observed
    have head := AssemblyConcrete.eval_stack_budget_erases (SectorLisp.X86.runtime_eval_resource_budget_erases headBudget)
    have tailSource := AssemblyConcrete.evlis_stack_budget_erases (SectorLisp.X86.runtime_evlis_resource_budget_erases tailBudget)
    have fullSource := AssemblyConcrete.Evlis.cons nonNil cell head tailSource
    have inputHeadBound := (SectorLisp.X86.assembly_fetch_words pre.representation.runtime.evaluation cell).1.1
    have headHeap := AssemblyConcrete.eval_heap_invariant semantic.eval.data.next head invariant.valid
      (SectorLisp.X86.ptr_in_heap_old inputHeadBound) (SectorLisp.X86.ptr_in_heap_old pre.environmentBound) (Nat.le_refl _)
      (SectorLisp.X86.runtime_rep_atomic_below pre.representation.runtime)
    have headInvariant : SectorLisp.X86.RuntimeRecursiveInvariant headOutput :=
      SectorLisp.X86.runtime_recursive_invariant_transport invariant headHeap.1
        (AssemblyConcrete.eval_name_frame head).1 (AssemblyConcrete.eval_atomic_fields head)
    have implementation := evals .patched semantic headOutput expression localEnvironment headValue headEvents worldBefore worldMiddle
      headReserve spareReserve headBudget invariant observedHead
    have headCovered : 4+(15904+headReserve+spareReserve)≤15904+AssemblyConcrete.evlisStackReserve headReserve tailReserve+spareReserve := by
      unfold AssemblyConcrete.evlisStackReserve;omega
    have tailCovered : 4+(15904+tailReserve+spareReserve)≤15904+AssemblyConcrete.evlisStackReserve headReserve tailReserve+spareReserve := by
      unfold AssemblyConcrete.evlisStackReserve;omega
    obtain ⟨child,headCount,prefixEvents,prefixRun,prefixCore,prefixBios,childIP,childDI,tailBound,childAX,headBound,childSP,returnWord,savedHead,childCommon,childData,childWords,childQuiet,childStub⟩ :=
      fullCompile_evlis_source_head_tail_local_resource_firmware_bios_events
        (headReserve:=15904+headReserve+spareReserve) (childReserve:=15904+tailReserve+spareReserve)
        worldBefore worldMiddle SectorLisp.X86.readerMachineContext ⟨0,2⟩ auxiliary profiles haltProfile waitProfile compiled pre stub data entry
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
    obtain ⟨returned,tailCount,tailEvents,tailRun,tailCore,tailBios,tailSemantic,tailReturn,tailData⟩ :=
      tailIH worldMiddle worldAfter observedTail spareReserve child childCommon childStub childData childIP childDI tailBound tailCapacity currentStatic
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
      fullCompile_evlis_cons_pop_bios_events worldAfter profiles haltProfile waitProfile compiled tailReturn.common tailData ip returnedUpper platform {tailReturn.quiet with inputs:=rfl}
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
    obtain ⟨final,lastEvents,lastRun,lastCore,lastBios,lastCommon,lastIP,lastAX,lastDI,lastSI,lastSP,lastData,lastWords,lastQuiet,lastFrame,lastStub⟩ :=
      fullCompile_native_cons14_firmware_bios_events (before:=popped) worldAfter profiles haltProfile waitProfile compiled restored popStub popData popIP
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
    have bios : SectorLisp.X86.BiosExecution (23+headCount+tailCount) before.bus.machine.arch final.bus.machine.arch worldBefore worldAfter (headEvents++tailObservations) := by
      have joined := SectorLisp.X86.bios_execution_append prefixBios (SectorLisp.X86.bios_execution_append tailBios (SectorLisp.X86.bios_execution_append popBios lastBios))
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using joined
    have restoredReturn := pre.source_evlis_return fullSource lastCommon outSP upper
    have boundary := fullCompile_initial_stack_boundary compiled lastData restoredReturn.dataSegment
    have resultBound : SectorLisp.X86.PtrInHeap (AssemblyConcrete.runtimeAlloc middle headValue tailValue).eval.data.next (.cell middle.eval.data.next) := by
      change _<_+1;omega
    exact ⟨final,23+headCount+tailCount,_,RunControl.steps_trans prefixRun (RunControl.steps_trans tailRun (RunControl.steps_trans (.next popRun (.refl _)) lastRun)),core,bios,fullSource,
      ⟨⟨lastAX,resultBound,outIP,outSP,restoredReturn,boundary,callers,
        {lastQuiet with inputs:=lastQuiet.inputs.trans (popQuiet.inputs.trans (tailReturn.quiet.inputs.trans childQuiet.inputs))}⟩,lastStub⟩,lastData⟩
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intros; trivial

end SlispCompiler.Correctness
