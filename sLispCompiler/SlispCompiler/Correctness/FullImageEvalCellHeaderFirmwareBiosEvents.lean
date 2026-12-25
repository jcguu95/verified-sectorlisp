import SlispCompiler.Correctness.FullImageEvalCellHeaderEvents
import SlispCompiler.Correctness.FullImageTeletypeStubLoaded
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
/- Actual415 XCHG/416 LODSW/417 CMP/420 MOV preserve complete RAM,
represented source state and loaded BIOS. Aided by Muse Spark and Codex. -/
theorem fullCompile_eval_cell_header_firmware_bios_events
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve address : Nat}
    {localEnvironment function arguments : Ptr} {environment : InterruptLifecycle.Environment Memory}
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=415)
    (cell : AssemblyLisp.fetch semantic.eval (.cell address)=some (function,arguments))
    (expressionWord : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.cell address))
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 4 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 4 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=SectorLisp.X86.evalCell4 before.bus.machine.arch ∧
      FullImageEvalCellHeaderPost image semantic.eval before.bus.machine.arch final.bus.machine.arch function arguments ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨final,events,run,core,bios,observed,arch,post,common,loaded,stack,words,resumed⟩ :=
    fullCompile_eval_cell_header_events world profiles haltProfile waitProfile compiled pre data entry cell expressionWord platform quiet
  have memory : final.bus.machine.arch.memory=before.bus.machine.arch.memory := by
    rw [arch];exact (SectorLisp.X86.eval_cell_header_frame before.bus.machine.arch).memory
  exact ⟨final,events,run,core,bios,arch,post,common,loaded,stub.memory_frame memory,stack,memory,words,resumed⟩
end SlispCompiler.Correctness
