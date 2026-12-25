/- Read20 generalization for the original finite keyboard domain.
   Reuses the exact instruction proofs while removing only unused initial-data
   transport; actual resource, RAM, segment, caller and queue conclusions remain.
   Aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageRead20LiveBranchEntrySourceEvents
import SlispCompiler.Correctness.FullImageRead20LiveTrampolineSourceEvents
import SlispCompiler.Correctness.FullImageRead20LiveBufferGuardSourceEvents
import SlispCompiler.Correctness.FullImageRead21SourceKeyboardStoreExchange
import SlispCompiler.Correctness.FullImageTokenBoundaryFrame
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 8000000
set_option maxRecDepth 262144
/- Every nonspace scanner iteration appends the actual pending byte, checks
   the current buffer and reaches the real keyboard entry with natural queue.
   Aided by Muse Spark and Codex. -/
theorem fullCompile_getToken_nonspace_look_protected_source_events
    (queued : Bool) (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target scratch limit reserve : Nat} {token : List Byte}
    {keyboardCursor : Word} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (found : lookupLabel image.labels 20=.ok target) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 target)
    (tokenRep : SectorLisp.X86.TokenPrefixRep before.bus.machine.arch scratch token)
    (destination : before.bus.machine.arch.regs .di=BitVec.ofNat 16 (scratch+token.length))
    (room : scratch+token.length+1<65536)
    (heapScratch : 32768+4*semantic.eval.data.next≤(before.bus.machine.arch.regs .di).toNat)
    (safe : (before.bus.machine.arch.regs .di).toNat≤(SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe).toNat)
    (belowBoundary : (before.bus.machine.arch.regs .di).toNat<65532)
    (nonspace : 32<(SectorLisp.X86.readByteReg before.bus.machine.arch .dl).toNat)
    (queue : before.bus.machine.prefetch.bytes=if queued then [0x88] else [])
    (cursor : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+(if queued then 1 else 0)))
    (oddQueued : queued=true → target%2=1)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ (final : InputControl.State Memory) (events : List RunControl.Event),
      lookupLabel image.labels 21=.ok (target+26) ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 9 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 9 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (target+26) ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit reserve ∧
      SectorLisp.X86.TokenPrefixRep final.bus.machine.arch scratch (token++[SectorLisp.X86.readByteReg before.bus.machine.arch .dl]) ∧
      final.bus.machine.arch.regs .di=BitVec.ofNat 16 (scratch+token.length+1) ∧
      SectorLisp.X86.readByteReg final.bus.machine.arch .dl=SectorLisp.X86.readByteReg before.bus.machine.arch .dl ∧
      (BitVec.ofNat 8 (final.bus.machine.arch.regs .si).toNat : Byte)=SectorLisp.X86.readByteReg before.bus.machine.arch .dl ∧
      (∀ reg : SectorLisp.X86.Reg,reg≠.di → reg≠.ax → reg≠.si → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      (∀ offset : Word,offset.toNat+1<32768 → SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.prefetch.bytes=(if target%2=0 then [] else [0x31]) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+26+(if target%2=0 then 0 else 1)) ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffe=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffc=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffc ∧
      FullImageNativeEventReady before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨compared,compareEvents,compareRun,_,_,compareBios,_,compareIp,compareAl,compareRegs,_,below,comparePre,
    compareMemory,compareSegments,compareWords,compareQueue,compareCursor,compareReady,compareStub,compareKeyboard⟩ :=
    fullCompile_read20_live_branch_entry_source_events queued world profiles haltProfile waitProfile compiled pre keyboard stub
      found entry queue cursor oddQueued platform ready
  have noSpace : SectorLisp.X86.conditionHolds compared.bus.machine.arch.flags .belowOrEqual=false := by
    rw [below];exact decide_eq_false (by omega)
  obtain ⟨next,dispatched,dispatchEvents,_,dispatchRun,_,_,dispatchBios,dispatchIp,dispatchRegs,_,dispatchPre,
    dispatchMemory,dispatchSegments,dispatchWords,dispatchQuiet,dispatchStub,dispatchKeyboard⟩ :=
    fullCompile_read20_live_trampoline_source_events world profiles haltProfile waitProfile compiled comparePre compareKeyboard compareStub
      found compareIp compareQueue compareCursor platform {compareReady with inputs:=rfl}
  have dispatchEntry : dispatched.bus.machine.arch.ip=BitVec.ofNat 16 (target+12) := by simpa only [noSpace,Bool.false_eq_true,ite_false] using dispatchIp
  have dispatchSafe : (dispatched.bus.machine.arch.regs .di).toNat≤(SectorLisp.X86.loadWord dispatched.bus.machine.arch .ds 0xfffe).toNat := by
    rw [dispatchRegs,compareRegs .di (by decide)]
    unfold SectorLisp.X86.loadWord
    rw [dispatchMemory,dispatchSegments,compareMemory,compareSegments]
    exact safe
  obtain ⟨guarded,guardEvents,guardRun,_,_,guardBios,guardIp,guardRegs,guardPre,guardMemory,guardSegments,guardWords,
    guardQuiet,guardStub,guardKeyboard⟩ :=
    fullCompile_read20_live_buffer_guard_source_events world profiles haltProfile waitProfile compiled dispatchPre dispatchKeyboard dispatchStub
      found dispatchEntry dispatchSafe platform {dispatchQuiet with inputs:=rfl}
  have memory : guarded.bus.machine.arch.memory=before.bus.machine.arch.memory := guardMemory.trans (dispatchMemory.trans compareMemory)
  have segments : guarded.bus.machine.arch.segments=before.bus.machine.arch.segments := guardSegments.trans (dispatchSegments.trans compareSegments)
  have registers (reg : SectorLisp.X86.Reg) (notAx : reg≠.ax) : guarded.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg := by
    rw [guardRegs,dispatchRegs];exact compareRegs reg notAx
  have guardToken : SectorLisp.X86.TokenPrefixRep guarded.bus.machine.arch scratch token := by
    refine ⟨tokenRep.bound,tokenRep.nonzero,?_⟩
    intro i inside
    rw [memory,segments]
    exact tokenRep.bytes i inside
  have guardAl : SectorLisp.X86.readByteReg guarded.bus.machine.arch .al=SectorLisp.X86.readByteReg before.bus.machine.arch .dl := by
    unfold SectorLisp.X86.readByteReg
    rw [guardRegs,dispatchRegs]
    exact compareAl
  have nonzero : SectorLisp.X86.readByteReg guarded.bus.machine.arch .al≠0 := by
    intro zero
    have equal := congrArg BitVec.toNat guardAl
    rw [zero] at equal
    change 0=(SectorLisp.X86.readByteReg before.bus.machine.arch .dl).toNat at equal
    omega
  obtain ⟨final,storeEvents,returned,storeRun,_,_,storeBios,storeActual,finalIp,finalDi,_,finalSi,storeRegs,finalPre,finalToken,storeWords,
    _,finalQueue,finalCursor,storeReady,finalStub,finalKeyboard⟩ :=
    fullCompile_read21_source_keyboard_store_exchange world profiles haltProfile waitProfile compiled guardPre guardKeyboard guardStub found guardIp
      guardToken ((registers .di (by decide)).trans destination) room nonzero (by rw [registers .di (by decide)];exact heapScratch) platform {guardQuiet with inputs:=rfl}
  have finalRegs (reg : SectorLisp.X86.Reg) (notDi : reg≠.di) (notAx : reg≠.ax) (notSi : reg≠.si) :
      final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg :=
    (storeRegs reg notDi notAx notSi).trans (registers reg notAx)
  have pending : SectorLisp.X86.readByteReg final.bus.machine.arch .dl=SectorLisp.X86.readByteReg before.bus.machine.arch .dl := by
    simp only [SectorLisp.X86.readByteReg,SectorLisp.X86.byteRegWord,SectorLisp.X86.byteRegHigh]
    rw [finalRegs .dx (by decide) (by decide) (by decide)]
  have saved : (BitVec.ofNat 8 (final.bus.machine.arch.regs .si).toNat : Byte)=SectorLisp.X86.readByteReg before.bus.machine.arch .dl := by
    rw [finalSi]
    have low : (BitVec.ofNat 8 (guarded.bus.machine.arch.regs .ax).toNat : Byte)=SectorLisp.X86.readByteReg guarded.bus.machine.arch .al := by
      apply BitVec.eq_of_toNat_eq
      simp [SectorLisp.X86.readByteReg,SectorLisp.X86.byteRegWord,SectorLisp.X86.byteRegHigh]
    exact low.trans guardAl
  have di : final.bus.machine.arch.regs .di=BitVec.ofNat 16 (scratch+token.length+1) := by
    rw [finalDi,registers .di (by decide),destination]
    exact BitVec.ofNat_add_ofNat (scratch+token.length) 1
  have words (offset : Word) (bound : offset.toNat+1<32768) :=
    (storeWords offset bound).trans ((guardWords offset).trans ((dispatchWords offset).trans (compareWords offset)))
  have guardDs : guarded.bus.machine.arch.segments .ds=0x7c0 := guardPre.representation.runtime.evaluation.heap.ds
  have guardEs : guarded.bus.machine.arch.segments .es=0x7c0 :=
    (guardPre.extraSegment.trans guardPre.dataSegment.symm).trans guardDs
  have belowGuard : (guarded.bus.machine.arch.regs .di).toNat<65532 := by
    rw [registers .di (by decide)];exact belowBoundary
  have upperWord (offset : Word) (below : 65532≤offset.toNat) (bounded : offset.toNat+1<65536) :
      SectorLisp.X86.loadWord final.bus.machine.arch .ds offset=SectorLisp.X86.loadWord before.bus.machine.arch .ds offset := by
    rw [storeActual]
    change SectorLisp.X86.loadWord (SectorLisp.X86.getTokenStore guarded.bus.machine.arch) .ds offset=_
    rw [fullImage_token_store_upper_word guardDs guardEs (by omega) bounded]
    unfold SectorLisp.X86.loadWord
    rw [memory,segments]
  have buffer := upperWord 0xfffe (by decide) (by decide)
  have boundary := upperWord 0xfffc (by decide) (by decide)
  have combined := SectorLisp.X86.bios_execution_append
    (SectorLisp.X86.bios_execution_append (SectorLisp.X86.bios_execution_append compareBios dispatchBios) guardBios) storeBios
  simp only [List.nil_append] at combined
  exact ⟨final,((compareEvents++dispatchEvents)++guardEvents)++storeEvents,returned,
    RunControl.steps_trans (RunControl.steps_trans (RunControl.steps_trans compareRun dispatchRun) guardRun) storeRun,
    SectorLisp.X86.bios_execution_steps combined,combined,finalIp,finalPre,by simpa only [guardAl] using finalToken,di,pending,saved,
    finalRegs,words,finalQueue,finalCursor,
    buffer,boundary,((compareReady.trans dispatchQuiet.toNativeReady).trans guardQuiet.toNativeReady).trans storeReady,finalStub,finalKeyboard⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_getToken_nonspace_look_protected_source_events
