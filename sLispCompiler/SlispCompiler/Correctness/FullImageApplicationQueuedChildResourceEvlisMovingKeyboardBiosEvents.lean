import SlispCompiler.Correctness.FullImageApplicationQueuedPreludeKeyboardBiosEvents
import SlispCompiler.Correctness.FullImageEvlisLocalResourceMovingKeyboardBiosGoal
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
/-- Actual application429 CALL constructs full source-resource Evlis
without finite-round reserve loss. Aided by Muse Spark and Codex.
Actual Evlis
under this specific Evlis child proof duty, returning435 with source values,
observations/world and original function/mark/environment slots. No atomic
argument restriction or successful tail machine history is a premise. -/
theorem fullCompile_application_queued_child_resource_evlis_moving_keyboard_bios_events
    (_auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {policy : AssemblyConcrete.StackPolicy}
    {observations : List SectorLisp.X86.BiosEvent} {worldBefore worldAfter : SectorLisp.X86.BiosWorld}
    {text : String} {image : Image} {semantic output : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {headerStart : SectorLisp.X86.State}
    {keyboardCursor : SectorLisp.X86.Word} {limit resourceReserve spareReserve : Nat} {function arguments localEnvironment values : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit (15912+resourceReserve+spareReserve) localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch worldBefore keyboardCursor)
    (application : FullImageEvalApplicationEntryPost image semantic.eval headerStart before.bus.machine.arch function arguments)
    (_source : SectorLisp.X86.RuntimeEvlisResourceBudget policy limit semantic arguments localEnvironment output values observations resourceReserve)
    (_observed : SectorLisp.X86.observeBiosEvents worldBefore observations=some worldAfter)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (capacity : output.eval.data.next<8192) (staticBound : image.initialHeap.size≤semantic.eval.data.next)
    (invariant : SectorLisp.X86.RuntimeRecursiveInvariant semantic)
    (child : FullImageEvlisLocalResourceMovingKeyboardBiosGoal image limit environment profiles haltProfile waitProfile
      semantic output arguments localEnvironment values observations resourceReserve worldBefore worldAfter)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImagePairlisQueuedQuiet before before 0x52 429 430) :
    ∃ final count events finalCursor,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps count before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution count before.bus.machine.arch final.bus.machine.arch worldBefore worldAfter observations ∧
      AssemblyConcrete.Evlis SectorLisp.X86.readerMachineContext ⟨0,2⟩ semantic arguments localEnvironment output values observations ∧
      final.bus.machine.arch.ip=435 ∧ final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr values ∧
      SectorLisp.X86.PtrInHeap output.eval.data.next values ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-6 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (before.bus.machine.arch.regs .sp-2-2-2)=SectorLisp.X86.encodePtr function ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (before.bus.machine.arch.regs .sp-2-2)=SectorLisp.X86.encodeCell semantic.eval.data.next ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (before.bus.machine.arch.regs .sp-2)=SectorLisp.X86.encodePtr localEnvironment ∧
      FullImageCallPre image output final.bus.machine.arch limit (15906+resourceReserve+spareReserve) localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch worldAfter finalCursor := by
  obtain ⟨middle,headEvents,headRun,headCore,headBios,headArch,headSource,headCommon,headData,headWords,headQuiet,headFrame,headStub,headKeyboard⟩ :=
    fullCompile_application_queued_prelude4_keyboard_bios_events (childReserve:=15904+resourceReserve+spareReserve) worldBefore profiles haltProfile waitProfile compiled pre stub keyboard application data (by omega) (by omega) platform quiet
  have stack : middle.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-8 := by rw [headSource.stack];simp only [BitVec.sub_sub];rfl
  have number : (middle.bus.machine.arch.regs .sp).toNat=(before.bus.machine.arch.regs .sp).toNat-8 := by
    rw [stack];have h : (before.bus.machine.arch.regs .sp-8).toNat=(before.bus.machine.arch.regs .sp).toNat-8 := by
      simpa using SectorLisp.X86.word_decrement_toNat (before.bus.machine.arch.regs .sp) 8 (by have := pre.room.lower;omega)
    exact h
  have upper : (middle.bus.machine.arch.regs .sp).toNat+3<32768 := by rw [number];have := pre.room.lower;have := pre.room.upper;omega
  obtain ⟨final,tailCount,tailEvents,finalCursor,tailRun,tailCore,tailBios,tailSource,returned,returnedData,returnedKeyboard⟩ :=
    child spareReserve middle keyboardCursor headCommon headStub headData headKeyboard
      headSource.entry headSource.argumentsWord headSource.argumentsBound capacity staticBound invariant upper platform {headQuiet with inputs:=rfl}
  have ip : final.bus.machine.arch.ip=435 := returned.returnIP.trans headSource.returnWord
  have sp : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-6 := by rw [returned.returnSP,stack];simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have fnNat : (before.bus.machine.arch.regs .sp-2-2-2).toNat=(before.bus.machine.arch.regs .sp).toNat-6 := by
    have h := SectorLisp.X86.word_decrement_toNat (before.bus.machine.arch.regs .sp) 6 (by have := pre.room.lower;omega)
    simpa [BitVec.sub_sub] using h
  have markNat : (before.bus.machine.arch.regs .sp-2-2).toNat=(before.bus.machine.arch.regs .sp).toNat-4 := by
    have h := SectorLisp.X86.word_decrement_toNat (before.bus.machine.arch.regs .sp) 4 (by have := pre.room.lower;omega)
    simpa [BitVec.sub_sub] using h
  have envNat : (before.bus.machine.arch.regs .sp-2).toNat=(before.bus.machine.arch.regs .sp).toNat-2 := by
    simpa using SectorLisp.X86.word_decrement_toNat (before.bus.machine.arch.regs .sp) 2 (by have := pre.room.lower;omega)
  have fn := (returned.callerWords _ (by rw [fnNat,number];omega) (by rw [fnNat];have := pre.room.upper;omega)).trans headSource.savedFunction
  have mark := (returned.callerWords _ (by rw [markNat,number];omega) (by rw [markNat];have := pre.room.upper;omega)).trans headSource.savedMark
  have env := (returned.callerWords _ (by rw [envNat,number];omega) (by rw [envNat];have := pre.room.upper;omega)).trans headSource.savedEnvironment
  have callers (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bounded : offset.toNat+1<32768) :=
    (returned.callerWords offset (by rw [number];omega) bounded).trans (headWords offset above bounded)
  have bios : SectorLisp.X86.BiosExecution (4+tailCount) before.bus.machine.arch final.bus.machine.arch worldBefore worldAfter observations := by
    simpa using SectorLisp.X86.bios_execution_append headBios tailBios
  have restored := pre.atomic_decrement_six returned.common sp
    (show 6+(15906+resourceReserve+spareReserve)≤15912+resourceReserve+spareReserve by omega)
    (AssemblyConcrete.evlis_atomic_fields tailSource)
  exact ⟨final,4+tailCount,_,finalCursor,RunControl.steps_trans headRun tailRun,fullImageGcArchitectureCore_steps_trans headCore tailCore,bios,tailSource,
    ip,returned.resultWord,returned.resultBound,sp,fn,mark,env,restored,returnedData,callers,
    {returned.quiet with inputs:=returned.quiet.inputs.trans headQuiet.inputs},returned.firmware,returnedKeyboard⟩
end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_application_queued_child_resource_evlis_moving_keyboard_bios_events
