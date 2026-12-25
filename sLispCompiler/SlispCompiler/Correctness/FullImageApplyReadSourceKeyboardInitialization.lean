import SlispCompiler.Correctness.FullImageApplyReadSourceKeyboardGuardEntry
import SlispCompiler.Correctness.FullImageRead9SourceKeyboardInitialization
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
/- Actual seventeen-instruction READ334-to-label20 initialization, with true
MOV DI,CX scratch, original pending, saved185 and complete keyboard/control.
The odd-alignment retained88 byte is compiler-derived, not an input oracle.
Full scanner/reader recursion remains open. Aided by Muse Spark and Codex. -/
theorem fullCompile_apply_read_source_keyboard_initialization
    (auxiliary : Bool) (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic output : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {symbol limit reserve sourceReserve : Nat}
    {localEnvironment arguments result : Ptr} {observations : List SectorLisp.X86.BiosEvent}
    {policy : AssemblyConcrete.StackPolicy} {environment : InterruptLifecycle.Environment Memory}
    {keyboardCursor : SectorLisp.X86.Word}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (source : SectorLisp.X86.RuntimeApplyResourceBudget policy limit semantic (.atom symbol) arguments
      localEnvironment output result observations sourceReserve)
    (kind : AssemblyLisp.builtinKind symbol=.read)
    (functionWord : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.atom symbol))
    (argumentWord : before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr arguments)
    (entry : before.bus.machine.arch.ip=334)
    (nativeReserve : 15906≤reserve)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ first rest target final events,
      lookupLabel image.labels 9=.ok target ∧ lookupLabel image.labels 20=.ok (target+14) ∧
      symbol=23 ∧ AssemblyLisp.fetch semantic.eval arguments=some (first,rest) ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 17 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 17 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 17 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (target+14) ∧
      final.bus.machine.arch.regs .di=SectorLisp.X86.encodeCell semantic.eval.data.next ∧
      SectorLisp.X86.TokenPrefixRep final.bus.machine.arch (32768+4*semantic.eval.data.next) [] ∧
      SectorLisp.X86.PtrInHeap semantic.eval.data.next first ∧
      SectorLisp.X86.readByteReg final.bus.machine.arch .dl=(AssemblyConcrete.readerInput semantic).pending ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit (reserve-2) ∧ DataBytesLoaded image final.bus.machine.arch ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=185 ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.prefetch.bytes=(if (target+12)%2=0 then [] else [0x88]) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+14+(if (target+12)%2=0 then 0 else 1)) ∧
      FullImageNativeEventReady before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨first,rest,target,middle,prefixEvents,found,symbolEq,cell,prefixRun,prefixCpu,prefixCore,prefixBios,middleIP,middleDI,
    firstBound,middlePending,common,middleData,middleStack,middleSaved,words,middleQuiet,middleStub,middleKeyboard⟩ :=
    fullCompile_apply_read_source_keyboard_guard_entry auxiliary world profiles haltProfile waitProfile compiled pre stub keyboard data
      source kind functionWord argumentWord entry nativeReserve platform quiet
  obtain ⟨final,event,nextFound,movRun,movCpu,movCore,movBios,same,finalIP,di,empty,stack,pending,finalPre,finalData,
    memory,segments,movWords,queue,cursor,finalReady,finalStub,finalKeyboard⟩ :=
    fullCompile_read9_source_keyboard_initialization world profiles haltProfile waitProfile compiled common
      middleKeyboard middleStub middleData found middleIP platform {middleQuiet with inputs:=rfl}
  have callerStack : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 := stack.trans middleStack
  have saved : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=185 := by
    rw [stack];exact (movWords _).trans middleSaved
  have callerWords (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat)
      (bounded : offset.toNat+1<32768) :
      SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset :=
    (movWords offset).trans (words offset above bounded)
  exact ⟨first,rest,target,final,_,found,nextFound,symbolEq,cell,
    RunControl.steps_trans prefixRun (.next movRun (.refl _)),
    fullImageConsCpu_steps_trans prefixCpu (.succ movCpu (.zero _)),
    fullImageGcArchitectureCore_steps_trans prefixCore (.succ movCore (.zero _)),
    SectorLisp.X86.bios_execution_append prefixBios movBios,finalIP,di,empty,firstBound,pending.trans middlePending,
    finalPre,finalData,callerStack,saved,callerWords,queue,cursor,
    {finalReady with inputs:=finalReady.inputs.trans middleQuiet.inputs},finalStub,finalKeyboard⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_apply_read_source_keyboard_initialization
