import SlispCompiler.Correctness.FullImageEvlisNonemptyHeadKeyboardBiosEvents
import SlispCompiler.Correctness.FullImageEvlisTailPreludeKeyboardBiosEvents
import SlispCompiler.Correctness.FullImageEvalIngressMovingKeyboardBiosInterface
/- Aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageSourceOffsetResources
import SlispCompiler.Correctness.FullImageEvlisNonemptyHeadBiosEvents
import SlispCompiler.Correctness.FullImageEvalSourceBiosImplementation
import SectorLisp.X86.RuntimeRecursiveInvariant
import SlispCompiler.Correctness.FullImageEvlisTailPreludeBiosEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
/-- General source head-to-tail composition at real CALL409/234/223/239.
Source heap preservation derives tail liveness after arbitrary head effects.
Head and tail reserves use their own source budgets; parent minus-two restoration removes the former six-byte reserve loss. The universal Eval implementation is an explicit open source induction
obligation, not a supplied successful child history. -/
theorem fullCompile_evlis_source_head_tail_local_resource_moving_keyboard_bios_events
    (worldBefore worldAfter : SectorLisp.X86.BiosWorld) (reader : AssemblyReader.ReaderContext) (printer : AssemblyPrinter.PrintContext)
    (_auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic output : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve headReserve childReserve : Nat} {localEnvironment items head tail headValue : Ptr}
    {observations : List SectorLisp.X86.BiosEvent} {environment : InterruptLifecycle.Environment Memory} {keyboardCursor : SectorLisp.X86.Word}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch worldBefore keyboardCursor)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=223)
    (headCovered : 4+headReserve≤reserve) (tailCovered : 4+childReserve≤reserve)
    (headMinimum : 15904≤headReserve) (nativeReserve : 15904≤childReserve)
    (cell : AssemblyLisp.fetch semantic.eval items=some (head,tail))
    (itemsWord : before.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr items)
    (itemsBound : SectorLisp.X86.PtrInHeap semantic.eval.data.next items) (nonNil : items≠.atom 0)
    (source : AssemblyConcrete.Eval reader printer semantic head localEnvironment output headValue observations)
    (invariant : SectorLisp.X86.RuntimeRecursiveInvariant semantic)
    (implementation : FullImageEvalIngressSourceMovingKeyboardBiosImplementation .patched image semantic output head localEnvironment headValue observations
      worldBefore worldAfter limit headReserve environment profiles haltProfile waitProfile)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final headCount events finalCursor,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps (8+headCount) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (8+headCount) before.bus.machine.arch final.bus.machine.arch worldBefore worldAfter observations ∧
      final.bus.machine.arch.ip=223 ∧ final.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr tail ∧
      SectorLisp.X86.PtrInHeap output.eval.data.next tail ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr headValue ∧ SectorLisp.X86.PtrInHeap output.eval.data.next headValue ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2-2 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=239 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp+2)=SectorLisp.X86.encodePtr headValue ∧
      FullImageCallPre image output final.bus.machine.arch limit childReserve localEnvironment ∧ DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch worldAfter finalCursor := by
  obtain ⟨child,prefixEvents,prefixRun,prefixCore,prefixBios,childIP,headWord,headBound,items,childSP,returnWord,savedTail,tailBound,childCommon,childData,childWords,childQuiet,childStub,childKeyboard⟩ :=
    fullCompile_evlis_nonempty_head5_keyboard_bios_events (childReserve:=headReserve) worldBefore profiles haltProfile waitProfile compiled pre stub keyboard data
      (by omega) (by omega) cell itemsWord entry itemsBound nonNil platform quiet
  have parentLower := pre.room.lower
  have parentUpper := pre.room.upper
  have childStack : child.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-4 := by rw [childSP];simp only [BitVec.sub_sub];rfl
  have childNat : (child.bus.machine.arch.regs .sp).toNat=(before.bus.machine.arch.regs .sp).toNat-4 := by
    rw [childStack];have number : (before.bus.machine.arch.regs .sp-4).toNat=(before.bus.machine.arch.regs .sp).toNat-4 := by
      simpa using SectorLisp.X86.word_decrement_toNat (before.bus.machine.arch.regs .sp) 4 (by omega)
    exact number
  have childUpper : (child.bus.machine.arch.regs .sp).toNat+5<32768 := by rw [childNat];omega
  obtain ⟨returned,headCount,headEvents,headCursor,headRun,headCore,headBios,headMeaning,headReturn,headKeyboard⟩ :=
    implementation child keyboardCursor childCommon childStub childData childKeyboard childIP (by omega) headBound headWord (by omega) platform {childQuiet with inputs:=rfl}
  have heap := AssemblyConcrete.eval_heap_invariant semantic.eval.data.next source invariant.valid
    (SectorLisp.X86.ptr_in_heap_old headBound) (SectorLisp.X86.ptr_in_heap_old pre.environmentBound) (Nat.le_refl _)
    (SectorLisp.X86.runtime_rep_atomic_below pre.representation.runtime)
  have returnedNat : (returned.bus.machine.arch.regs .sp).toNat=(child.bus.machine.arch.regs .sp).toNat+2 := by
    rw [headReturn.returnSP];simp only [BitVec.toNat_add,show (2 : Word).toNat=2 by rfl];omega
  have ip : returned.bus.machine.arch.ip=234 := headReturn.returnIP.trans returnWord
  have returnedUpper : (returned.bus.machine.arch.regs .sp).toNat+3<32768 := by rw [returnedNat];omega
  have nextOffset : (child.bus.machine.arch.regs .sp+2).toNat=(child.bus.machine.arch.regs .sp).toNat+2 := by
    simp only [BitVec.toNat_add,show (2 : Word).toNat=2 by rfl];omega
  have saved : SectorLisp.X86.loadWord returned.bus.machine.arch .ss (returned.bus.machine.arch.regs .sp)=SectorLisp.X86.encodePtr tail := by
    rw [headReturn.returnSP]
    exact (headReturn.callerWords _ (by rw [nextOffset];omega) (by rw [nextOffset];omega)).trans savedTail
  have sourceTailBound : SectorLisp.X86.PtrInHeap output.eval.data.next tail := SectorLisp.X86.ptrInHeap_mono heap.2.1.1 tailBound
  have returnedSP : returned.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 := by
    rw [headReturn.returnSP,childStack];simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have returnedCommon := pre.source_eval_decrement_two source headReturn.common returnedSP
    (show 2+(childReserve+2)≤reserve by omega)
  obtain ⟨final,tailEvents,tailRun,tailCore,tailBios,finalIP,di,finalTailBound,ax,finalHeadBound,tailSP,tailReturn,finalSaved,common,loaded,tailWords,tailQuiet,tailStub,tailKeyboard⟩ :=
    fullCompile_evlis_tail_prelude3_keyboard_bios_events (childReserve:=childReserve) worldAfter profiles haltProfile waitProfile compiled returnedCommon headReturn.firmware headKeyboard headReturn.data ip
      (by omega) nativeReserve saved headReturn.resultWord sourceTailBound headReturn.resultBound returnedUpper platform {headReturn.quiet with inputs:=rfl}
  have stack : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2-2 := by
    rw [tailSP,headReturn.returnSP,childStack];simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have callers (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bounded : offset.toNat+1<32768) :=
    (tailWords offset (by rw [returnedNat,childNat];omega) bounded).trans
      ((headReturn.callerWords offset (by rw [childNat];omega) bounded).trans (childWords offset above bounded))
  have core : SectorLisp.X86.ArchitectureCore.Steps (8+headCount) before.bus.machine.arch final.bus.machine.arch := by
    have joined := fullImageGcArchitectureCore_steps_trans prefixCore (fullImageGcArchitectureCore_steps_trans headCore tailCore)
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using joined
  have bios : SectorLisp.X86.BiosExecution (8+headCount) before.bus.machine.arch final.bus.machine.arch worldBefore worldAfter observations := by
    have joined := SectorLisp.X86.bios_execution_append prefixBios (SectorLisp.X86.bios_execution_append headBios tailBios)
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using joined
  exact ⟨final,headCount,_,headCursor,RunControl.steps_trans prefixRun (RunControl.steps_trans headRun tailRun),core,bios,
    finalIP,di,finalTailBound,ax,finalHeadBound,stack,tailReturn,finalSaved,common,loaded,callers,
    {tailQuiet with inputs:=tailQuiet.inputs.trans (headReturn.quiet.inputs.trans childQuiet.inputs)},tailStub,tailKeyboard⟩
end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_evlis_source_head_tail_local_resource_moving_keyboard_bios_events
