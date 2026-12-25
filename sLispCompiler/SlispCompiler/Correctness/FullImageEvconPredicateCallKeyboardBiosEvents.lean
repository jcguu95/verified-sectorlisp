import SlispCompiler.Correctness.FullImageEvconPreludeKeyboardBiosEvents
import SlispCompiler.Correctness.FullImageEvconMovBiosEvents
import SlispCompiler.Correctness.FullImageEvconLodsBiosEvents
import SlispCompiler.Correctness.FullImageEvconCallBiosEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

/-- Uniform390 predicate CALL from actual source clauses; all four instruction
witnesses construct true397 return/saved clauses, loaded firmware and child resources without callee outcomes. -/
theorem fullCompile_evcon_predicate_call_keyboard_bios_events
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {keyboardCursor : SectorLisp.X86.Word}
    {before : InputControl.State Memory} {limit reserve childReserve : Nat} {localEnvironment clauses clause rest test body : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch biosWorld keyboardCursor)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=390)
    (covered : 4+childReserve≤reserve) (nativeReserve : 15904≤childReserve)
    (clauseCell : AssemblyLisp.fetch semantic.eval clauses=some (clause,rest))
    (testCell : AssemblyLisp.fetch semantic.eval clause=some (test,body))
    (clausesWord : before.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr clauses)
    (_clausesBound : SectorLisp.X86.PtrInHeap semantic.eval.data.next clauses)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final : InputControl.State Memory, ∃ events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 4 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 4 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      final.bus.machine.arch.ip=409 ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr test ∧
      SectorLisp.X86.PtrInHeap semantic.eval.data.next test ∧
      final.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr clauses ∧
      final.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr clause+2 ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2-2 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=397 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp+2)=SectorLisp.X86.encodePtr clauses ∧
      FullImageCallPre image semantic final.bus.machine.arch limit childReserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch biosWorld keyboardCursor := by
  have pushCovered : 2+(childReserve+2)≤reserve := by omega
  have floor : 4098≤(before.bus.machine.arch.regs .sp).toNat := by have := pre.room.lower;omega
  obtain ⟨pushed,pushEvent,pushRun,pushCore,pushBios,pushArch,pushIP,pushSP,pushRegs,pushSaved,pushCommon,pushData,pushWords,pushQuiet,pushStub,pushKeyboard⟩ :=
    fullCompile_evcon_push_keyboard_bios_events biosWorld profiles haltProfile waitProfile compiled pre stub keyboard data entry pushCovered floor platform quiet
  have pushedDI : pushed.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr clauses := (pushRegs .di (by decide)).trans clausesWord
  have freshPush : FullImagePairlisQueuedQuiet pushed pushed 0x8b 391 392 := {pushQuiet with inputs:=rfl}
  obtain ⟨moved,movEvent,movRun,movCore,movBios,clauseWord,clauseBound,movRegs,movCommon,movData,movWords,movQuiet,movStub,movKeyboard⟩ :=
    fullCompile_evcon_mov_keyboard_bios_events biosWorld profiles haltProfile waitProfile compiled pushCommon pushStub pushKeyboard pushData clauseCell pushedDI platform freshPush
  have freshMov : FullImagePairlisQueuedQuiet moved moved 0xad 393 394 := {movQuiet with inputs:=rfl}
  obtain ⟨lodsed,lodsEvent,lodsRun,lodsCore,lodsBios,lodsIP,testWord,testBound,si,lodsRegs,lodsCommon,lodsData,lodsWords,lodsQuiet,lodsStub,lodsKeyboard⟩ :=
    fullCompile_evcon_lods_keyboard_bios_events biosWorld profiles haltProfile waitProfile compiled movCommon movStub movKeyboard movData testCell clauseWord platform freshMov
  have lodsSP : lodsed.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 :=
    (lodsRegs .sp (by decide) (by decide)).trans ((movRegs .sp (by decide)).trans pushSP)
  have oldLower : 2≤(before.bus.machine.arch.regs .sp).toNat := by omega
  have lodsNat : (lodsed.bus.machine.arch.regs .sp).toNat=(before.bus.machine.arch.regs .sp).toNat-2 := by
    rw [lodsSP];exact SectorLisp.X86.word_decrement_toNat _ 2 oldLower
  have callFloor : 4098≤(lodsed.bus.machine.arch.regs .sp).toNat := by rw [lodsNat];have := pre.room.lower;omega
  have callCovered : 2+childReserve≤childReserve+2 := by omega
  have freshLods : FullImageGcRecursiveEventQuiet lodsed lodsed := {lodsQuiet with inputs:=rfl}
  obtain ⟨final,callEvent,callRun,callCore,callBios,finalIP,returnWord,callSP,callRegs,common,loaded,callWords,callQuiet,callStub,finalKeyboard⟩ :=
    fullCompile_evcon_call_keyboard_bios_events biosWorld profiles haltProfile waitProfile compiled lodsCommon lodsStub lodsKeyboard lodsData callCovered lodsIP callFloor platform freshLods
  have saved : SectorLisp.X86.loadWord lodsed.bus.machine.arch .ss (lodsed.bus.machine.arch.regs .sp)=SectorLisp.X86.encodePtr clauses := by
    rw [lodsRegs .sp (by decide) (by decide),movRegs .sp (by decide)]
    exact (lodsWords _).trans ((movWords _).trans (pushSaved.trans clausesWord))
  have offset : final.bus.machine.arch.regs .sp+2=lodsed.bus.machine.arch.regs .sp := by rw [callSP,BitVec.sub_add_cancel]
  have finalSaved : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp+2)=SectorLisp.X86.encodePtr clauses := by
    rw [offset];exact (callWords _ (by omega) lodsCommon.room.upper).trans saved
  have core : SectorLisp.X86.ArchitectureCore.Steps 4 before.bus.machine.arch final.bus.machine.arch :=
    .succ pushCore (.succ movCore (.succ lodsCore (.succ callCore (.zero _))))
  have appended := SectorLisp.X86.bios_execution_append pushBios (SectorLisp.X86.bios_execution_append movBios
    (SectorLisp.X86.bios_execution_append lodsBios callBios))
  have bios : SectorLisp.X86.BiosExecution 4 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] := by simpa using appended
  have ready := pushQuiet.toNativeReady.trans (movQuiet.toNativeReady.trans (lodsQuiet.toNativeReady.trans callQuiet.toNativeReady))
  refine ⟨final,_,.next pushRun (.next movRun (.next lodsRun (.next callRun (.refl _)))),core,bios,finalIP,
    (callRegs .ax (by decide)).trans testWord,testBound,(callRegs .di (by decide)).trans ((lodsRegs .di (by decide) (by decide)).trans ((movRegs .di (by decide)).trans pushedDI)),
    (callRegs .si (by decide)).trans (si.trans (congrArg (fun w : Word => w+2) clauseWord)),?_,returnWord,finalSaved,common,loaded,?_,
    ready.fresh callQuiet.queue callQuiet.cursor,callStub,finalKeyboard⟩
  · rw [callSP,lodsSP]
  · intro offset above bounded
    exact (callWords offset (by rw [lodsNat];omega) bounded).trans
      ((lodsWords offset).trans ((movWords offset).trans (pushWords offset above bounded)))

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_evcon_predicate_call_keyboard_bios_events
