import SlispCompiler.Correctness.FullImageApplyReadSourceKeyboardPrefixBiosEvents
import SlispCompiler.Correctness.FullImageRead180SourceKeyboardEventEntry
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
/- Full actual334-to182 source READ prefix: ten dispatch/header instructions
and MOV DX,BP preserve source/resources/caller/keyboard at the SAME InputControl
endpoint. DX carries outer pending, so the endpoint uses ExecutionPre.
The complete raw182 reader and resource guards remain separate open duties.
Aided by Muse Spark and Codex. -/
theorem fullCompile_apply_read_source_keyboard_event_entry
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
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ first rest final events,
      symbol=23 ∧ AssemblyLisp.fetch semantic.eval arguments=some (first,rest) ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 11 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 11 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 11 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=182 ∧ final.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr first ∧
      SectorLisp.X86.PtrInHeap semantic.eval.data.next first ∧
      SectorLisp.X86.readByteReg final.bus.machine.arch .dl=(AssemblyConcrete.readerInput semantic).pending ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit reserve ∧ DataBytesLoaded image final.bus.machine.arch ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨first,rest,middle,prefixEvents,symbolEq,cell,prefixRun,prefixCpu,prefixCore,prefixBios,middleIP,middleDI,
    firstBound,frame,common,middleData,words,middleQuiet,middleStub,middleKeyboard⟩ :=
    fullCompile_apply_read_source_keyboard_prefix_bios_events auxiliary world profiles haltProfile waitProfile compiled pre stub keyboard data
      source kind functionWord argumentWord entry platform quiet
  obtain ⟨final,event,movRun,movCpu,movBios,same,finalIP,stack,pending,finalPre,finalData,memory,segments,finalWords,
    finalQuiet,finalKeyboard⟩ := fullCompile_read180_source_keyboard_event_entry world profiles haltProfile waitProfile compiled
      common.toExecutionPre middleKeyboard middleData middleIP platform {middleQuiet with inputs:=rfl}
  have di : final.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr first := by
    rw [same];exact middleDI
  have callerStack : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := stack.trans (frame.registers .sp (by decide))
  have sameMemory : final.bus.machine.arch.memory=before.bus.machine.arch.memory := memory.trans frame.memory
  exact ⟨first,rest,final,_,symbolEq,cell,RunControl.steps_trans prefixRun (.next movRun (.refl _)),
    fullImageConsCpu_steps_trans prefixCpu (.succ movCpu (.zero _)),
    fullImageGcArchitectureCore_steps_trans prefixCore (.succ (SectorLisp.X86.ArchitectureCore.base_step_lift movCpu) (.zero _)),
    SectorLisp.X86.bios_execution_append prefixBios movBios,finalIP,di,firstBound,pending,finalPre,finalData,callerStack,sameMemory,
    fun offset => (finalWords offset).trans (words offset),
    {finalQuiet with inputs:=finalQuiet.inputs.trans middleQuiet.inputs},middleStub.memory_frame memory,finalKeyboard⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_apply_read_source_keyboard_event_entry
