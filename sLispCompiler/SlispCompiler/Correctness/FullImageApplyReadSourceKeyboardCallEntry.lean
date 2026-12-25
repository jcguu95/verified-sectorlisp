import SlispCompiler.Correctness.FullImageApplyReadSourceKeyboardEventEntry
import SlispCompiler.Correctness.FullImageRead182SourceKeyboardCallEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
/- Actual source READ334-to86 twelve-instruction prefix, including the true
raw182 CALL/return185. The source first fetch, pending, resource charge and
complete keyboard remain at the SAME scheduler endpoint.
The patched86 jump/scanner/reader remain open. Aided by Muse Spark and Codex. -/
theorem fullCompile_apply_read_source_keyboard_call_entry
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
    (_covered : 2≤reserve) (dataFloor : 4098≤512+reserve)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ first rest final events,
      symbol=23 ∧ AssemblyLisp.fetch semantic.eval arguments=some (first,rest) ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 12 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 12 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 12 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=86 ∧ final.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr first ∧
      SectorLisp.X86.PtrInHeap semantic.eval.data.next first ∧
      SectorLisp.X86.readByteReg final.bus.machine.arch .dl=(AssemblyConcrete.readerInput semantic).pending ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit (reserve-2) ∧ DataBytesLoaded image final.bus.machine.arch ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=185 ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨first,rest,middle,prefixEvents,symbolEq,cell,prefixRun,prefixCpu,prefixCore,prefixBios,middleIP,middleDI,
    firstBound,middlePending,common,middleData,middleStack,middleMemory,words,middleQuiet,middleStub,middleKeyboard⟩ :=
    fullCompile_apply_read_source_keyboard_event_entry auxiliary world profiles haltProfile waitProfile compiled pre stub keyboard data
      source kind functionWord argumentWord entry platform quiet
  obtain ⟨final,callEvents,callRun,callCpu,callCore,callBios,same,finalIP,stack,saved,registers,pending,finalPre,finalData,
    boundary,finalWords,finalQuiet,finalStub,finalKeyboard⟩ :=
    fullCompile_read182_source_keyboard_call_events world profiles haltProfile waitProfile compiled common
      (childReserve:=reserve-2) (by omega) dataFloor middleStub middleKeyboard middleData middleIP platform
      {middleQuiet with inputs:=rfl}
  have di : final.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr first := (registers .di (by decide)).trans middleDI
  have callerStack : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 := by rw [stack,middleStack]
  have callerWords (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat)
      (bounded : offset.toNat+1<32768) :
      SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset :=
    (finalWords offset (by rw [middleStack];exact above) bounded).trans (words offset)
  exact ⟨first,rest,final,_,symbolEq,cell,RunControl.steps_trans prefixRun callRun,
    fullImageConsCpu_steps_trans prefixCpu callCpu,fullImageGcArchitectureCore_steps_trans prefixCore callCore,
    SectorLisp.X86.bios_execution_append prefixBios callBios,finalIP,di,firstBound,pending.trans middlePending,
    finalPre,finalData,callerStack,saved,callerWords,
    {finalQuiet with inputs:=finalQuiet.inputs.trans middleQuiet.inputs},finalStub,finalKeyboard⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_apply_read_source_keyboard_call_entry
