import SlispCompiler.Correctness.FullImageInternReturnBoundarySourceEvents
import SlispCompiler.Correctness.FullImageInternQueuedReturnBoundarySourceEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
/- Accept the actual matched-jump or copied-name queue without flushing it.
   Aided by Muse Spark and Codex. -/
theorem fullCompile_intern_natural_return_boundary_source_events
    (world : SectorLisp.X86.BiosWorld) (queued : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {frontier : Word} {limit reserve target : Nat}
    {keyboardCursor : Word} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageInternSearchResources image semantic before.bus.machine.arch frontier limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (found : lookupLabel image.labels 33=.ok target) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 target)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (queue : before.bus.machine.prefetch.bytes=if queued then [0x59] else [])
    (cursor : before.bus.machine.prefetch.nextOffset=before.bus.machine.arch.ip+(if queued then 1 else 0))
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ (final : InputControl.State Memory) (events : List RunControl.Event),
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 2 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      FullImageReturnedExecutionPre image semantic final.bus.machine.arch limit (reserve+4) ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp+2) ∧
      final.bus.machine.arch.regs .cx=frontier ∧ final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+4 ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧ final.bus.machine.arch.flags=before.bus.machine.arch.flags ∧
      (∀ reg : SectorLisp.X86.Reg,reg≠.cx → reg≠.sp → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  cases queued
  · simp only [Bool.false_eq_true,ite_false] at queue cursor
    have naturalCursor : before.bus.machine.prefetch.nextOffset=before.bus.machine.arch.ip :=
      cursor.trans (BitVec.add_zero _)
    exact fullCompile_intern_return_boundary_source_events world profiles haltProfile waitProfile
      compiled pre keyboard found entry upper queue naturalCursor platform ready
  · simp only [ite_true] at queue cursor
    exact fullCompile_intern_queued_return_boundary_source_events world profiles haltProfile waitProfile
      compiled pre keyboard found entry upper queue cursor platform ready
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_intern_natural_return_boundary_source_events
