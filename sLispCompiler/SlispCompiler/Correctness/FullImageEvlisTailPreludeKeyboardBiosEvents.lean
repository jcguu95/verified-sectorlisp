import SlispCompiler.Correctness.FullImageEvlisKeyboardSitesBiosEvents
import SlispCompiler.Correctness.FullImageEvlisTailPopBiosEvents
import SlispCompiler.Correctness.FullImageEvlisTailPushBiosEvents
import SlispCompiler.Correctness.FullImageEvlisTailCallBiosEvents
/- Firmware-bearing actual endpoints. Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
/-- Actual head-return tail setup restores saved CDR, replaces that slot by
head result, then writes true239. Only higher caller words are preserved;
the saved-tail slot is intentionally replaced by the head value. -/
theorem fullCompile_evlis_tail_prelude3_keyboard_bios_events
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve childReserve : Nat} {localEnvironment tail headValue : Ptr}
    {environment : InterruptLifecycle.Environment Memory} {keyboardCursor : SectorLisp.X86.Word}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch biosWorld keyboardCursor)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=234)
    (covered : 2+childReserve≤reserve) (nativeReserve : 15904≤childReserve)
    (savedTail : SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp)=SectorLisp.X86.encodePtr tail)
    (headWord : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr headValue)
    (tailBound : SectorLisp.X86.PtrInHeap semantic.eval.data.next tail) (headBound : SectorLisp.X86.PtrInHeap semantic.eval.data.next headValue)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 3 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      final.bus.machine.arch.ip=223 ∧
      final.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr tail ∧
      SectorLisp.X86.PtrInHeap semantic.eval.data.next tail ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr headValue ∧
      SectorLisp.X86.PtrInHeap semantic.eval.data.next headValue ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=239 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp+2)=SectorLisp.X86.encodePtr headValue ∧
      FullImageCallPre image semantic final.bus.machine.arch limit childReserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat+2≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch biosWorld keyboardCursor := by
  obtain ⟨popEvent,popRun,popCore,popBios,popCommon,popData,popWords,popQuiet⟩ :=
    fullCompile_evlis_tail_pop_bios_events biosWorld profiles haltProfile waitProfile compiled pre data entry upper platform quiet
  let popped := fullImageFreshPopDiReturned profiles before
  have popSP : popped.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 := rfl
  have popNat : (popped.bus.machine.arch.regs .sp).toNat=(before.bus.machine.arch.regs .sp).toNat+2 := by
    rw [popSP];simp only [BitVec.toNat_add,show (2 : Word).toNat=2 by rfl];omega
  have popDI : popped.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr tail := savedTail
  have popAX : popped.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr headValue := headWord
  have floor : 4098≤(popped.bus.machine.arch.regs .sp).toNat := by rw [popNat];have := pre.room.lower;omega
  obtain ⟨pushEvent,pushRun,pushCore,pushBios,pushCommon,pushData,pushSaved,pushWords,pushQuiet⟩ :=
    fullCompile_evlis_tail_push_bios_events (before:=popped) (childReserve:=childReserve+2) biosWorld profiles haltProfile waitProfile compiled popCommon popData
      (by omega) floor platform {popQuiet with inputs:=rfl}
  let pushed := fullImageQueuedPushAxReturned profiles popped
  have pushSP : pushed.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := by
    change popped.bus.machine.arch.regs .sp-2=_;rw [popSP,BitVec.add_sub_cancel]
  have pushDI : pushed.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr tail := popDI
  have pushAX : pushed.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr headValue := popAX
  have pushIP : pushed.bus.machine.arch.ip=236 := by change popped.bus.machine.arch.ip+1=236;rw [popQuiet.entry];rfl
  have callFloor : 4098≤(pushed.bus.machine.arch.regs .sp).toNat := by rw [pushSP];have := pre.room.lower;omega
  have popStub : FullImageTeletypeStubLoaded popped.bus.machine.arch := stub.memory_frame (by rfl)
  have ss : popped.bus.machine.arch.segments .ss=0x7c0 := by
    rw [popCommon.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have pushNumber : (popped.bus.machine.arch.regs .sp-2).toNat=(before.bus.machine.arch.regs .sp).toNat := by
    rw [popSP,BitVec.add_sub_cancel]
  have stored := fullImage_teletype_stub_stack_store popStub ss
    (show (popped.bus.machine.arch.regs .sp-2).toNat+1<32768 by rw [pushNumber];exact pre.room.upper)
    (popped.bus.machine.arch.regs .ax)
  have pushStub : FullImageTeletypeStubLoaded pushed.bus.machine.arch := stored.memory_frame (by rfl)
  have popKeyboard : FullImageKeyboardEnvironment popped.bus.machine.arch biosWorld keyboardCursor := keyboard.memory_frame (by rfl)
  have pushKeyboard : FullImageKeyboardEnvironment pushed.bus.machine.arch biosWorld keyboardCursor := by
    have storedKeyboard := popKeyboard.boot_word (offset:=popped.bus.machine.arch.regs .sp-2)
      (value:=popped.bus.machine.arch.regs .ax) ss (by rw [pushNumber];have := pre.room.upper;omega)
    exact storedKeyboard.memory_frame (by rfl)
  obtain ⟨final,callEvent,callRun,callCore,callBios,ip,returnWord,callSP,callRegs,common,loaded,callWords,callQuiet,callStub,callKeyboard⟩ :=
    fullCompile_evlis_tail_call_keyboard_bios_events (before:=pushed) (childReserve:=childReserve) biosWorld profiles haltProfile waitProfile compiled pushCommon pushStub pushKeyboard pushData
      (by omega) pushIP callFloor platform {pushQuiet with inputs:=rfl}
  have offset : final.bus.machine.arch.regs .sp+2=pushed.bus.machine.arch.regs .sp := by rw [callSP,BitVec.sub_add_cancel]
  have savedHead : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp+2)=SectorLisp.X86.encodePtr headValue := by
    rw [offset];exact (callWords (pushed.bus.machine.arch.regs .sp) (Nat.le_refl _) pushCommon.room.upper).trans (pushSaved.trans popAX)
  have bios : SectorLisp.X86.BiosExecution 3 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] := by
    simpa using SectorLisp.X86.bios_execution_append popBios (SectorLisp.X86.bios_execution_append pushBios callBios)
  have ready := popQuiet.toNativeReady.trans (pushQuiet.toNativeReady.trans callQuiet.toNativeReady)
  refine ⟨final,_,.next popRun (.next pushRun (.next callRun (.refl _))),.succ popCore (.succ pushCore (.succ callCore (.zero _))),bios,
    ip,(callRegs .di (by decide)).trans pushDI,tailBound,(callRegs .ax (by decide)).trans pushAX,headBound,?_,returnWord,savedHead,common,loaded,?_,
    ready.fresh callQuiet.queue callQuiet.cursor,callStub,callKeyboard⟩
  · rw [callSP,pushSP]
  · intro offset above bounded
    exact (callWords offset (by rw [pushSP];omega) bounded).trans
      ((pushWords offset (by rw [popNat];exact above) bounded).trans (popWords offset))
end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_evlis_tail_prelude3_keyboard_bios_events
