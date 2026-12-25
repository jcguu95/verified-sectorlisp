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
/- A whitespace scanner iteration preserves the token and jumps to the keyboard
   with the actual empty prefetch queue. Aided by Muse Spark and Codex. -/
theorem fullCompile_getToken_whitespace_look_protected_source_events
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
    (whitespace : (SectorLisp.X86.readByteReg before.bus.machine.arch .dl).toNat≤32)
    (queue : before.bus.machine.prefetch.bytes=if queued then [0x88] else [])
    (cursor : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+(if queued then 1 else 0)))
    (oddQueued : queued=true → target%2=1)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ (next : Nat) (final : InputControl.State Memory) (events : List RunControl.Event),
      lookupLabel image.labels 21=.ok next ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 4 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 4 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 next ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit reserve ∧
      SectorLisp.X86.TokenPrefixRep final.bus.machine.arch scratch token ∧
      final.bus.machine.arch.regs .di=BitVec.ofNat 16 (scratch+token.length) ∧
      SectorLisp.X86.readByteReg final.bus.machine.arch .dl=SectorLisp.X86.readByteReg before.bus.machine.arch .dl ∧
      (∀ reg : SectorLisp.X86.Reg,reg≠.ax → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffe=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffc=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffc ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageNativeEventReady before final ∧
      FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨compared,compareEvents,compareRun,_,_,compareBios,_,compareIp,_,compareRegs,_,below,comparePre,
    compareMemory,compareSegments,compareWords,compareQueue,compareCursor,compareReady,compareStub,compareKeyboard⟩ :=
    fullCompile_read20_live_branch_entry_source_events queued world profiles haltProfile waitProfile compiled pre keyboard stub
      found entry queue cursor oddQueued platform ready
  have space : SectorLisp.X86.conditionHolds compared.bus.machine.arch.flags .belowOrEqual=true := by
    rw [below];exact decide_eq_true whitespace
  obtain ⟨next,final,dispatchEvents,returned,dispatchRun,_,_,dispatchBios,dispatchIp,dispatchRegs,_,dispatchPre,
    dispatchMemory,dispatchSegments,dispatchWords,dispatchQuiet,dispatchStub,dispatchKeyboard⟩ :=
    fullCompile_read20_live_trampoline_source_events world profiles haltProfile waitProfile compiled comparePre compareKeyboard compareStub
      found compareIp compareQueue compareCursor platform {compareReady with inputs:=rfl}
  have finalIp : final.bus.machine.arch.ip=BitVec.ofNat 16 next := by simpa only [space,ite_true] using dispatchIp
  have memory : final.bus.machine.arch.memory=before.bus.machine.arch.memory := dispatchMemory.trans compareMemory
  have segments : final.bus.machine.arch.segments=before.bus.machine.arch.segments := dispatchSegments.trans compareSegments
  have registers (reg : SectorLisp.X86.Reg) (notAx : reg≠.ax) : final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg := by
    rw [dispatchRegs];exact compareRegs reg notAx
  have tokenPost : SectorLisp.X86.TokenPrefixRep final.bus.machine.arch scratch token := by
    refine ⟨tokenRep.bound,tokenRep.nonzero,?_⟩
    intro i inside;rw [memory,segments];exact tokenRep.bytes i inside
  have pending : SectorLisp.X86.readByteReg final.bus.machine.arch .dl=SectorLisp.X86.readByteReg before.bus.machine.arch .dl := by
    simp only [SectorLisp.X86.readByteReg,SectorLisp.X86.byteRegWord,SectorLisp.X86.byteRegHigh]
    rw [registers .dx (by decide)]
  have upperWord (offset : Word) :
      SectorLisp.X86.loadWord final.bus.machine.arch .ds offset=SectorLisp.X86.loadWord before.bus.machine.arch .ds offset := by
    unfold SectorLisp.X86.loadWord
    rw [memory,segments]
  have combined := SectorLisp.X86.bios_execution_append compareBios dispatchBios
  simp only [List.nil_append] at combined
  exact ⟨next,final,compareEvents++dispatchEvents,returned,RunControl.steps_trans compareRun dispatchRun,
    SectorLisp.X86.bios_execution_steps combined,combined,finalIp,dispatchPre,tokenPost,
    (registers .di (by decide)).trans destination,pending,registers,
    fun offset => (dispatchWords offset).trans (compareWords offset),
    upperWord 0xfffe,upperWord 0xfffc,{dispatchQuiet with inputs:=dispatchQuiet.inputs.trans compareReady.inputs},compareReady.trans dispatchQuiet.toNativeReady,dispatchStub,dispatchKeyboard⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_getToken_whitespace_look_protected_source_events
