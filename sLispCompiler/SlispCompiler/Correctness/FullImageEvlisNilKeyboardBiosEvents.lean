import SlispCompiler.Correctness.FullImageEchoQueueReturn
import SlispCompiler.Correctness.FullImageEvlisFirmwareSitesBiosEvents
import SlispCompiler.Correctness.FullImageEvlisDispatchBiosEvents
import SlispCompiler.Correctness.FullImageEvlisXchgBiosEvents
import SlispCompiler.Correctness.FullImageEvlisRetBiosEvents
import SectorLisp.X86.EvlisNil
/- Firmware-bearing actual endpoints. Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

/-- Complete actual compiler-image Evlis NIL base, including true RAM RET,
source rule and two recovered reserve bytes on the SAME event/Core/BIOS path. -/
theorem fullCompile_evlis_nil4_keyboard_bios_events
    (biosWorld : SectorLisp.X86.BiosWorld) (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory} {keyboardCursor : SectorLisp.X86.Word}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch biosWorld keyboardCursor)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=223)
    (nil : before.bus.machine.arch.regs .di=0) (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 4 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 4 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      final.bus.machine.arch=SectorLisp.X86.evlisNil2 auxiliary before.bus.machine.arch ∧
      AssemblyConcrete.Evlis readerContext printContext semantic (.atom 0) localEnvironment semantic (.atom 0) [] ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.atom 0) ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      FullImageCallPre image semantic final.bus.machine.arch limit (reserve+2) localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch biosWorld keyboardCursor := by
  obtain ⟨middle,headEvents,headRun,headCore,headBios,headArch,headIP,headRegs,headCommon,headData,headWords,headReady,headNil⟩ :=
    fullCompile_evlis_dispatch2_bios_events biosWorld auxiliary profiles haltProfile waitProfile compiled pre data entry platform quiet
  have middleIP : middle.bus.machine.arch.ip=249 := by rw [headIP,ite_eq_left nil]
  obtain ⟨xchgEvent,xchgRun,xchgCore,xchgBios,xchgCommon,xchgData,xchgWords,xchgQuiet⟩ :=
    fullCompile_evlis_xchg_bios_events biosWorld profiles haltProfile waitProfile compiled headCommon headData middleIP platform {headNil nil with inputs:=rfl}
  let value := fullImageXchgFreshReturned profiles middle
  let final := fullImageRetFreshReturned profiles value
  have valueIP : value.bus.machine.arch.ip=250 := by change middle.bus.machine.arch.ip+1=250;rw [middleIP];rfl
  have valueUpper : (value.bus.machine.arch.regs .sp).toNat+3<32768 := by change (middle.bus.machine.arch.regs .sp).toNat+3<32768;rw [headRegs];exact upper
  obtain ⟨retEvent,retRun,retCore,retBios,common,loaded,retWords,retQuiet⟩ :=
    fullCompile_evlis_ret_bios_events (before:=value) biosWorld profiles haltProfile waitProfile compiled xchgCommon xchgData valueIP valueUpper platform
      {xchgQuiet with inputs:=rfl}
  have valueArch : value.bus.machine.arch=SectorLisp.X86.evlisNil1 auxiliary before.bus.machine.arch := by
    change SectorLisp.X86.execute (.xchgReg .ax .di) 1 middle.bus.machine.arch=_
    rw [headArch];rfl
  have same : final.bus.machine.arch=SectorLisp.X86.evlisNil2 auxiliary before.bus.machine.arch := by
    change SectorLisp.X86.execute .ret 1 value.bus.machine.arch=_
    rw [valueArch];rfl
  have ax : final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.atom 0) := by
    change middle.bus.machine.arch.regs .di=_
    rw [headRegs,nil];rfl
  have stack : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 := by
    change middle.bus.machine.arch.regs .sp+2=_
    rw [headRegs]
  have ip : final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by
    change SectorLisp.X86.loadWord value.bus.machine.arch .ss (value.bus.machine.arch.regs .sp)=_
    change SectorLisp.X86.loadWord middle.bus.machine.arch .ss (middle.bus.machine.arch.regs .sp)=_
    rw [headRegs];exact headWords _
  have words (offset : Word) := (retWords offset).trans ((xchgWords offset).trans (headWords offset))
  have bios : SectorLisp.X86.BiosExecution 4 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] := by
    simpa using SectorLisp.X86.bios_execution_append headBios (SectorLisp.X86.bios_execution_append xchgBios retBios)
  have kept : FullImageTeletypeStubLoaded final.bus.machine.arch := stub.memory_frame (by
    rw [same]
    change (SectorLisp.X86.evlisDispatch auxiliary before.bus.machine.arch).memory=before.bus.machine.arch.memory
    exact (SectorLisp.X86.evlis_dispatch_frame auxiliary before.bus.machine.arch).memory)
  have keptKeyboard := keyboard.memory_frame (show final.bus.machine.arch.memory=before.bus.machine.arch.memory by
    rw [same]
    change (SectorLisp.X86.evlisDispatch auxiliary before.bus.machine.arch).memory=before.bus.machine.arch.memory
    exact (SectorLisp.X86.evlis_dispatch_frame auxiliary before.bus.machine.arch).memory)
  exact ⟨final,_,RunControl.steps_trans headRun (.next xchgRun (.next retRun (.refl _))),
    fullImageGcArchitectureCore_steps_trans headCore (.succ xchgCore (.succ retCore (.zero _))),bios,same,
    AssemblyConcrete.Evlis.nil semantic localEnvironment,ax,ip,stack,common,loaded,words,
    {retQuiet with inputs:=retQuiet.inputs.trans (xchgQuiet.inputs.trans (headNil nil).inputs)},kept,keptKeyboard⟩
end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_evlis_nil4_keyboard_bios_events
