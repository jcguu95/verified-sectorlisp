import SlispCompiler.Correctness.FullImageRead20SourceKeyboardBufferCmp
import SlispCompiler.Correctness.FullImageRead20SourceKeyboardBufferTrampoline
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
/- Three actual CMP/JA/E9 instructions reach the original STOSB site from a
live DI capacity premise, with one SAME source/caller/keyboard/control state.
Aided by Muse Spark and Codex. -/
theorem fullCompile_read20_source_keyboard_buffer_guard
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target limit reserve : Nat} {keyboardCursor : SectorLisp.X86.Word}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch) (data : DataBytesLoaded image before.bus.machine.arch)
    (found : lookupLabel image.labels 20=.ok target) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+12))
    (safe : (before.bus.machine.arch.regs .di).toNat≤(SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe).toNat)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 3 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (target+24) ∧ final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit reserve ∧ DataBytesLoaded image final.bus.machine.arch ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧ final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨middle,event,cmpRun,cmpCpu,cmpCore,cmpBios,_,middleIp,middleRegs,noAbove,common,middleData,
    middleMemory,middleSegments,middleWords,middleQueue,middleCursor,middleReady,middleStub,middleKeyboard⟩ :=
    fullCompile_read20_source_keyboard_buffer_cmp world profiles haltProfile waitProfile compiled pre keyboard stub data
      found entry safe platform quiet
  obtain ⟨error,final,events,_,tailRun,tailCpu,tailCore,tailBios,tailIp,tailRegs,_,finalPre,finalData,
    tailMemory,tailSegments,tailWords,finalQuiet,finalStub,finalKeyboard⟩ :=
    fullCompile_read20_source_keyboard_buffer_trampoline world profiles haltProfile waitProfile compiled common
      middleKeyboard middleStub middleData found (by simpa [Nat.add_assoc] using middleIp)
      middleQueue (by simpa [Nat.add_assoc] using middleCursor) platform {middleReady with inputs:=rfl}
  have finalIp : final.bus.machine.arch.ip=BitVec.ofNat 16 (target+24) := by
    simpa [noAbove,Nat.add_assoc] using tailIp
  exact ⟨final,_,RunControl.steps_trans (.next cmpRun (.refl _)) tailRun,
    fullImageConsCpu_steps_trans (.succ cmpCpu (.zero _)) tailCpu,
    fullImageGcArchitectureCore_steps_trans (.succ cmpCore (.zero _)) tailCore,
    SectorLisp.X86.bios_execution_append cmpBios tailBios,finalIp,tailRegs.trans middleRegs,finalPre,finalData,
    tailMemory.trans middleMemory,tailSegments.trans middleSegments,
    fun offset => (tailWords offset).trans (middleWords offset),
    {finalQuiet with inputs:=finalQuiet.inputs.trans middleReady.inputs},finalStub,finalKeyboard⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_read20_source_keyboard_buffer_guard
