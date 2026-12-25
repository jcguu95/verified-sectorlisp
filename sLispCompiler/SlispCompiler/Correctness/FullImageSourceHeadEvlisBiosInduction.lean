import SlispCompiler.Correctness.FullImageSourceHeadsBiosInterface
import SlispCompiler.Correctness.FullImageEvlisSourceReturnFrame
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
/-- Complete finite source Evlis induction constructs all actual tail calls,
Cons allocations and original caller returns. Arbitrary head effects and
output worlds are retained, under an explicit uniform source head obligation
and minimum reserve. Tail machine histories are constructed by induction,
not supplied. Full mutual Eval must still discharge the open head contract. -/
theorem fullCompile_source_head_evlis_bios_events
    (reader : AssemblyReader.ReaderContext) (printer : AssemblyPrinter.PrintContext)
    (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {allowed : AssemblyConcrete.RuntimeEvalState → Ptr → Ptr → AssemblyConcrete.RuntimeEvalState → Ptr → List SectorLisp.X86.BiosEvent → Prop}
    {semantic output : AssemblyConcrete.RuntimeEvalState} {items localEnvironment value : Ptr} {observations : List SectorLisp.X86.BiosEvent} {worldBefore worldAfter : SectorLisp.X86.BiosWorld} {rounds : Nat}
    (source : SourceHeadEvlisDerivation allowed reader printer semantic items localEnvironment output value observations worldBefore worldAfter rounds)
    {text : String} {image : Image} {before : InputControl.State Memory} {limit minimumReserve spareReserve : Nat}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit (minimumReserve+6*rounds+spareReserve) localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=223)
    (itemsWord : before.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr items)
    (itemsBound : SectorLisp.X86.PtrInHeap semantic.eval.data.next items)
    (capacity : output.eval.data.next<8192) (staticBound : image.initialHeap.size≤semantic.eval.data.next)
    (invariant : SectorLisp.X86.RuntimeRecursiveInvariant semantic)
    (nativeMinimum : 15904≤minimumReserve)
    (heads : FullImageSourceHeadsBiosRefine allowed reader printer image limit minimumReserve environment profiles haltProfile waitProfile)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final count events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps count before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution count before.bus.machine.arch final.bus.machine.arch worldBefore worldAfter observations ∧
      FullImageEvlisSourceReturn image output before final limit (minimumReserve+2+2*rounds+spareReserve) localEnvironment value := by
  induction source generalizing before spareReserve with
  | nil semantic localEnvironment world =>
    obtain ⟨final,events,run,core,bios,arch,source,ax,ip,sp,common,loaded,words,resumed⟩ :=
      fullCompile_evlis_nil4_bios_events (readerContext:=reader) (printContext:=printer) world auxiliary profiles haltProfile waitProfile compiled pre data entry itemsWord
        upper platform quiet
    have reserveEq : (minimumReserve+6*0+spareReserve)+2=minimumReserve+2+2*0+spareReserve := by omega
    exact ⟨final,4,events,run,core,bios,by
      refine ⟨?_,loaded,ax,?_,ip,sp,fun offset above bounded => words offset,resumed⟩
      · simpa only [reserveEq] using common
      · change 0<32768;decide⟩
  | @cons semantic headOutput middle items expression tail localEnvironment headValue tailValue headEvents tailObservations
      worldBefore worldMiddle worldAfter rounds nonNil cell head allowedHead observedHead tailSource ih =>
    have inputHeadBound := (SectorLisp.X86.assembly_fetch_words pre.representation.runtime.evaluation cell).1.1
    have headHeap := AssemblyConcrete.eval_heap_invariant semantic.eval.data.next head invariant.valid
      (SectorLisp.X86.ptr_in_heap_old inputHeadBound) (SectorLisp.X86.ptr_in_heap_old pre.environmentBound) (Nat.le_refl _)
      (SectorLisp.X86.runtime_rep_atomic_below pre.representation.runtime)
    have headInvariant := SectorLisp.X86.runtime_recursive_invariant_transport invariant headHeap.1
      (AssemblyConcrete.eval_name_frame head).1 (AssemblyConcrete.eval_atomic_fields head)
    have implementation := heads semantic headOutput expression localEnvironment headValue headEvents worldBefore worldMiddle
      (minimumReserve+6*rounds+spareReserve+2) head allowedHead invariant observedHead (by omega)
    obtain ⟨child,headCount,prefixEvents,prefixRun,prefixCore,prefixBios,childIP,childDI,tailBound,childAX,headBound,childSP,returnWord,savedHead,childCommon,childData,childWords,childQuiet⟩ :=
      fullCompile_evlis_source_head_tail_bios_events (childReserve:=minimumReserve+6*rounds+spareReserve) worldBefore worldMiddle reader printer auxiliary profiles haltProfile waitProfile compiled pre data entry
        (by omega) (by omega) cell itemsWord itemsBound nonNil head invariant implementation platform quiet
    have stack : child.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-4 := by rw [childSP];simp only [BitVec.sub_sub];rfl
    have number : (child.bus.machine.arch.regs .sp).toNat=(before.bus.machine.arch.regs .sp).toNat-4 := by
      rw [stack];have h : (before.bus.machine.arch.regs .sp-4).toNat=(before.bus.machine.arch.regs .sp).toNat-4 := by
        simpa using SectorLisp.X86.word_decrement_toNat (before.bus.machine.arch.regs .sp) 4 (by have := pre.room.lower;omega)
      exact h
    have childUpper : (child.bus.machine.arch.regs .sp).toNat+3<32768 := by rw [number];have := pre.room.lower;omega
    have tailHeap := AssemblyConcrete.evlis_heap_invariant headOutput.eval.data.next tailSource.source headInvariant.valid
      (SectorLisp.X86.ptr_in_heap_old tailBound) (SectorLisp.X86.ptr_in_heap_old childCommon.environmentBound) (Nat.le_refl _)
      (SectorLisp.X86.runtime_rep_atomic_below childCommon.representation.runtime)
    have currentStatic : image.initialHeap.size≤headOutput.eval.data.next := Nat.le_trans staticBound headHeap.2.1.1
    have tailCapacity : middle.eval.data.next<8192 := by
      change middle.eval.data.next+1<8192 at capacity
      omega
    obtain ⟨returned,tailCount,tailEvents,tailRun,tailCore,tailBios,tailReturn⟩ :=
      ih (before:=child) (spareReserve:=spareReserve) childCommon childData childIP childDI tailBound tailCapacity currentStatic headInvariant childUpper {childQuiet with inputs:=rfl}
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
      fullCompile_evlis_cons_pop_bios_events worldAfter profiles haltProfile waitProfile compiled tailReturn.common tailReturn.data ip returnedUpper platform {tailReturn.quiet with inputs:=rfl}
    let popped := fullImageFreshPopDiReturned profiles returned
    have popSP : popped.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := by
      change returned.bus.machine.arch.regs .sp+2=before.bus.machine.arch.regs .sp
      rw [tailReturn.returnSP,stack];simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    have popIP : popped.bus.machine.arch.ip=240 := by change returned.bus.machine.arch.ip+1=240;rw [ip];rfl
    have popDI : popped.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr headValue := saved
    have popAX : popped.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr tailValue := tailReturn.resultWord
    obtain ⟨final,lastEvents,lastRun,lastCore,lastBios,lastCommon,lastIP,lastAX,lastDI,lastSI,lastSP,lastData,lastWords,lastQuiet⟩ :=
      fullCompile_native_cons14_source_bios_events (before:=popped) worldAfter profiles haltProfile waitProfile compiled popCommon popData popIP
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
    have reserveEq : (minimumReserve+2+2*rounds+spareReserve)+2=minimumReserve+2+2*(rounds+1)+spareReserve := by omega
    have resultBound : SectorLisp.X86.PtrInHeap (AssemblyConcrete.runtimeAlloc middle headValue tailValue).eval.data.next (.cell middle.eval.data.next) := by change _<_+1;omega
    exact ⟨final,23+headCount+tailCount,_,RunControl.steps_trans prefixRun (RunControl.steps_trans tailRun (RunControl.steps_trans (.next popRun (.refl _)) lastRun)),core,bios,
      by refine ⟨?_,lastData,lastAX,resultBound,outIP,outSP,callers,?_⟩
         · simpa only [reserveEq] using lastCommon
         · exact {lastQuiet with inputs:=lastQuiet.inputs.trans (popQuiet.inputs.trans (tailReturn.quiet.inputs.trans childQuiet.inputs))}⟩
end SlispCompiler.Correctness
