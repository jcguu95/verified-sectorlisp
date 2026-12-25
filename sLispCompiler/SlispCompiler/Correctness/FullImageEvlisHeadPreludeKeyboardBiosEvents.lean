import SlispCompiler.Correctness.FullImageEvlisKeyboardSitesBiosEvents
import SlispCompiler.Correctness.FullImageEvlisHeadPushBiosEvents
import SlispCompiler.Correctness.FullImageEvlisHeadMovBiosEvents
import SlispCompiler.Correctness.FullImageEvlisHeadCallBiosEvents
/- Firmware-bearing actual endpoints. Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

/-- Actual227 PUSH CDR,229 MOV CAR and231 CALL Eval reach409 with true234,
source savedCDR and four charged bytes. No head Eval result is supplied. -/
theorem fullCompile_evlis_head_prelude3_keyboard_bios_events
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve childReserve : Nat} {localEnvironment items head tail : Ptr}
    {environment : InterruptLifecycle.Environment Memory} {keyboardCursor : SectorLisp.X86.Word}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch biosWorld keyboardCursor)
    (data : DataBytesLoaded image before.bus.machine.arch) (covered : 4+childReserve≤reserve) (nativeReserve : 15904≤childReserve)
    (cell : AssemblyLisp.fetch semantic.eval items=some (head,tail))
    (itemsWord : before.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr items)
    (platform : environment.platform=OperandBus.ramPlatform)
    (quiet : FullImagePairlisQueuedQuiet before before 0xff 227 228) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 3 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      final.bus.machine.arch.ip=409 ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr head ∧
      SectorLisp.X86.PtrInHeap semantic.eval.data.next head ∧
      final.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr items ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2-2 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=234 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp+2)=SectorLisp.X86.encodePtr tail ∧
      SectorLisp.X86.PtrInHeap semantic.eval.data.next tail ∧
      FullImageCallPre image semantic final.bus.machine.arch limit childReserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch biosWorld keyboardCursor := by
  have floor : 4098≤(before.bus.machine.arch.regs .sp).toNat := by have := pre.room.lower;omega
  obtain ⟨pushed,pushEvent,pushRun,pushCore,pushBios,pushArch,pushSaved,tailBound,pushSP,pushRegs,pushCommon,pushData,pushWords,pushQuiet,pushStub,pushKeyboard⟩ :=
    fullCompile_evlis_head_push_keyboard_bios_events (childReserve:=childReserve+2) biosWorld profiles haltProfile waitProfile compiled pre stub keyboard data
      (by omega) floor cell itemsWord platform quiet
  have pushedDI : pushed.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr items := (pushRegs .di (by decide)).trans itemsWord
  obtain ⟨moved,movEvent,movRun,movCore,movBios,headWord,headBound,movRegs,movCommon,movData,movWords,movQuiet,movStub,movKeyboard⟩ :=
    fullCompile_evlis_head_mov_keyboard_bios_events biosWorld profiles haltProfile waitProfile compiled pushCommon pushStub pushKeyboard pushData cell pushedDI platform
      {pushQuiet with inputs:=rfl}
  have movSP : moved.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 := (movRegs .sp (by decide)).trans pushSP
  have movNat : (moved.bus.machine.arch.regs .sp).toNat=(before.bus.machine.arch.regs .sp).toNat-2 := by
    rw [movSP];exact SectorLisp.X86.word_decrement_toNat _ 2 (by omega)
  have callFloor : 4098≤(moved.bus.machine.arch.regs .sp).toNat := by rw [movNat];have := pre.room.lower;omega
  obtain ⟨final,callEvent,callRun,callCore,callBios,finalIP,returnWord,callSP,callRegs,common,loaded,callWords,callQuiet,callStub,callKeyboard⟩ :=
    fullCompile_evlis_head_call_keyboard_bios_events (childReserve:=childReserve) biosWorld profiles haltProfile waitProfile compiled movCommon movStub movKeyboard movData (by omega)
      movQuiet.entry callFloor platform {movQuiet with inputs:=rfl}
  have saved : SectorLisp.X86.loadWord moved.bus.machine.arch .ss (moved.bus.machine.arch.regs .sp)=SectorLisp.X86.encodePtr tail := by
    rw [movRegs .sp (by decide)];exact (movWords _).trans pushSaved
  have offset : final.bus.machine.arch.regs .sp+2=moved.bus.machine.arch.regs .sp := by rw [callSP,BitVec.sub_add_cancel]
  have finalSaved : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp+2)=SectorLisp.X86.encodePtr tail := by
    rw [offset];exact (callWords _ (by omega) movCommon.room.upper).trans saved
  have bios : SectorLisp.X86.BiosExecution 3 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] := by
    simpa using SectorLisp.X86.bios_execution_append pushBios (SectorLisp.X86.bios_execution_append movBios callBios)
  have ready := pushQuiet.toNativeReady.trans (movQuiet.toNativeReady.trans callQuiet.toNativeReady)
  refine ⟨final,_,.next pushRun (.next movRun (.next callRun (.refl _))),.succ pushCore (.succ movCore (.succ callCore (.zero _))),bios,finalIP,
    (callRegs .ax (by decide)).trans headWord,headBound,(callRegs .di (by decide)).trans ((movRegs .di (by decide)).trans pushedDI),?_,
    returnWord,finalSaved,tailBound,common,loaded,?_,ready.fresh callQuiet.queue callQuiet.cursor,callStub,callKeyboard⟩
  · rw [callSP,movSP]
  · intro offset above bounded
    exact (callWords offset (by rw [movNat];omega) bounded).trans ((movWords offset).trans (pushWords offset above bounded))
end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_evlis_head_prelude3_keyboard_bios_events
