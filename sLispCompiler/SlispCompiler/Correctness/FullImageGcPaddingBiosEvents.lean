import SlispCompiler.Correctness.FullImageGcPaddingCpu
import SectorLisp.X86.BiosExecution
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
theorem fullCompile_gc_padding7_bios_events {text : String} {image : Image} {before : InputControl.State Memory}
    {environment : InterruptLifecycle.Environment Memory}
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = 440) (platform : environment.platform = OperandBus.ramPlatform)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary (fullImageGcPadding7Returned profiles before)) ∧
      SectorLisp.X86.ArchitectureCore.Steps 7 before.bus.machine.arch (fullImageGcPadding7Returned profiles before).bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 7 before.bus.machine.arch (fullImageGcPadding7Returned profiles before).bus.machine.arch biosWorld biosWorld [] ∧
      (fullImageGcPadding7Returned profiles before).bus.machine.arch = SectorLisp.X86.evalGcPadding7 before.bus.machine.arch ∧
      (fullImageGcPadding7Returned profiles before).bus.machine.arch.ip = 448 ∧
      FullImageGcRecursiveEventQuiet before (fullImageGcPadding7Returned profiles before) := by
  obtain ⟨events,run,core,same,ip,resumed⟩ := fullCompile_gc_padding7_events profiles haltProfile waitProfile compiled runtime cs entry platform quiet
  have cpu : SectorLisp.X86.RuntimeCore.Steps 7 before.bus.machine.arch (fullImageGcPadding7Returned profiles before).bus.machine.arch := by
    rw [same];exact fullCompile_gc_padding7_cpu compiled runtime cs entry
  exact ⟨events,run,core,SectorLisp.X86.bios_execution_base_steps cpu biosWorld,same,ip,resumed⟩
end SlispCompiler.Correctness
