import SlispCompiler.Correctness.FullImageApplyReadSourceKeyboardNativeEntry
import SlispCompiler.Correctness.FullImageRead9Guard3SourceKeyboardEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
/- Actual sixteen-instruction READ334-to-native9+12 prefix. The genuine
CALL/patch and CMP/JB/JMP derive the successful guard from original source
resources and the loader-backed current boundary, with the SAME pending,
keyboard, caller and return185. Scanner body remains separate.
Aided by Muse Spark and Codex. -/
theorem fullCompile_apply_read_source_keyboard_guard_entry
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
      lookupLabel image.labels 9=.ok target ∧
      symbol=23 ∧ AssemblyLisp.fetch semantic.eval arguments=some (first,rest) ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 16 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 16 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 16 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (target+12) ∧ final.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr first ∧
      SectorLisp.X86.PtrInHeap semantic.eval.data.next first ∧
      SectorLisp.X86.readByteReg final.bus.machine.arch .dl=(AssemblyConcrete.readerInput semantic).pending ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit (reserve-2) ∧ DataBytesLoaded image final.bus.machine.arch ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=185 ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨first,rest,target,middle,prefixEvents,found,symbolEq,cell,prefixRun,prefixCpu,prefixCore,prefixBios,middleIP,middleDI,
    firstBound,middlePending,common,middleData,middleStack,middleSaved,words,middleQuiet,middleStub,middleKeyboard⟩ :=
    fullCompile_apply_read_source_keyboard_native_entry auxiliary world profiles haltProfile waitProfile compiled pre stub keyboard data
      source kind functionWord argumentWord entry (by omega) (by omega) platform quiet
  have floor : 16416≤(middle.bus.machine.arch.regs .sp).toNat := by
    have lower := common.room.lower;omega
  obtain ⟨final,guardEvents,guardRun,guardCpu,guardCore,guardBios,finalPre,finalData,finalIP,
    registers,segments,memory,guardWords,finalQuiet,finalStub,finalKeyboard⟩ :=
    fullCompile_read9_guard3_source_keyboard_events world profiles haltProfile waitProfile compiled common middleStub
      middleKeyboard middleData floor found middleIP platform {middleQuiet with inputs:=rfl}
  have di : final.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr first := (congrFun registers .di).trans middleDI
  have callerStack : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 := (congrFun registers .sp).trans middleStack
  have pending : SectorLisp.X86.readByteReg final.bus.machine.arch .dl=(AssemblyConcrete.readerInput semantic).pending := by
    simpa only [SectorLisp.X86.readByteReg,registers] using middlePending
  have saved : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=185 := by
    rw [registers];exact (guardWords _).trans middleSaved
  have callerWords (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat)
      (bounded : offset.toNat+1<32768) :
      SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset :=
    (guardWords offset).trans (words offset above bounded)
  exact ⟨first,rest,target,final,_,found,symbolEq,cell,RunControl.steps_trans prefixRun guardRun,
    fullImageConsCpu_steps_trans prefixCpu guardCpu,fullImageGcArchitectureCore_steps_trans prefixCore guardCore,
    SectorLisp.X86.bios_execution_append prefixBios guardBios,finalIP,di,firstBound,pending,
    finalPre,finalData,callerStack,saved,callerWords,
    {finalQuiet with inputs:=finalQuiet.inputs.trans middleQuiet.inputs},finalStub,finalKeyboard⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_apply_read_source_keyboard_guard_entry
