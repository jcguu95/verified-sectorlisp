import SlispCompiler.Correctness.FullImageListRecursiveCallSourceEvents
import SlispCompiler.Correctness.FullImageListCloseDispatchSourceEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
/- Real closing test at291/293 leaves the actual E8 queue for295 CALL185.
   The token is already scanned; it is not read again.
   Aided by Muse Spark and Codex. -/
theorem fullCompile_list_nonclosing_object_call_source_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve childReserve scratch : Nat}
    {token : List Byte} {keyboardCursor : Word} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (covered : 2+childReserve≤reserve) (entry : before.bus.machine.arch.ip=291)
    (tokenRep : SectorLisp.X86.ScratchTokenRep before.bus.machine.arch scratch token) (high : 32768≤scratch)
    (closingClass : SectorLisp.X86.readByteReg before.bus.machine.arch .al=41 ↔ token=[41])
    (nonclosing : token≠[41])
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ (final : InputControl.State Memory) (events : List RunControl.Event),
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 3 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=185 ∧ final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=298 ∧
      (∀ reg : SectorLisp.X86.Reg,reg≠.sp → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit childReserve ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffe=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffc=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffc ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨compared,dispatched,dispatchEvents,dispatchRun,dispatchLength,dispatchCore,dispatchBios,
    comparedArch,dispatchArch,dispatchIP,dispatchRegs,dispatchMemory,dispatchSegments,dispatchPre,dispatchToken,
    dispatchWords,prefetch,dispatchReady,dispatchKeyboard⟩ :=
    fullCompile_list_close_dispatch_source_events world profiles haltProfile waitProfile compiled pre keyboard entry tokenRep platform quiet
  have notByte : ¬SectorLisp.X86.readByteReg before.bus.machine.arch .al=41 := fun h => nonclosing (closingClass.mp h)
  have callIP : dispatched.bus.machine.arch.ip=295 := by simpa only [notByte,↓reduceIte] using dispatchIP
  have cmpMemory : compared.bus.machine.arch.memory=before.bus.machine.arch.memory := by rw [comparedArch];rfl
  have cmpSegments : compared.bus.machine.arch.segments=before.bus.machine.arch.segments := by rw [comparedArch];rfl
  have fixed : compared.bus.machine.arch.segments .cs=0x2000 := by
    rw [cmpSegments,pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  have window := fullCompile_listRecursiveCall_originalWindow compiled pre.runtimeWrites
  have byte : compared.bus.machine.arch.memory (SectorLisp.X86.physical (compared.bus.machine.arch.segments .cs) 295)=0xe8 := by
    rw [cmpMemory,cmpSegments,pre.codeSegment];exact (window 0 (by decide)).trans (by decide)
  have highByte : BusAccess.highByte (fullImageFreshTripleWord compared.bus.machine 294)=0xe8 :=
    ((fullImageCode_word_bytes compared.bus.machine 294 fixed (by decide)).2.trans byte)
  have actualPrefetch : dispatched.bus.machine.prefetch=(fullImageShortBranchConsumed true compared.bus.machine 293).prefetch := by
    simpa only [notByte,↓reduceIte] using prefetch
  have queue : dispatched.bus.machine.prefetch.bytes=[0xe8] := by
    rw [actualPrefetch]
    change [BusAccess.highByte (fullImageFreshTripleWord compared.bus.machine 294)]=[0xe8]
    rw [highByte]
  have cursor : dispatched.bus.machine.prefetch.nextOffset=296 := by rw [actualPrefetch];rfl
  obtain ⟨final,callEvents,callRun,callCpu,callCore,callBios,callArch,finalIP,finalSp,saved,callRegs,callFlags,
    finalPre,finalToken,finalKeyboard,callBuffer,callBoundary,callWords,finalQuiet⟩ :=
    fullCompile_list_recursive_call_source_events true world profiles haltProfile waitProfile compiled dispatchPre dispatchKeyboard covered
      (Or.inl ⟨rfl,rfl⟩) callIP dispatchToken high queue cursor platform {dispatchReady with inputs:=rfl}
  have registers (reg : SectorLisp.X86.Reg) (notSp : reg≠.sp) := (callRegs reg notSp).trans (congrFun dispatchRegs reg)
  have buffer : SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffe=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe := by
    rw [callBuffer];unfold SectorLisp.X86.loadWord;rw [dispatchMemory,dispatchSegments]
  have boundary : SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffc=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffc := by
    rw [callBoundary];unfold SectorLisp.X86.loadWord;rw [dispatchMemory,dispatchSegments]
  have words (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bounded : offset.toNat+1<32768) :=
    (callWords offset (by rw [dispatchRegs];exact above) bounded).trans (dispatchWords offset)
  have bios := SectorLisp.X86.bios_execution_append dispatchBios callBios
  simp only [List.nil_append] at bios
  exact ⟨final,dispatchEvents++callEvents,RunControl.steps_trans dispatchRun callRun,
    SectorLisp.X86.bios_execution_steps bios,bios,finalIP,by rw [finalSp,dispatchRegs],saved,registers,
    finalPre,finalToken,finalKeyboard,buffer,boundary,words,
    {finalQuiet with inputs:=finalQuiet.inputs.trans dispatchReady.inputs}⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_list_nonclosing_object_call_source_events
