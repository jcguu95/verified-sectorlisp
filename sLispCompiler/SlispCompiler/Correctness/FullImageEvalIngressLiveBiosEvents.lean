import SlispCompiler.Correctness.FullImageEvalIngressBiosEvents
import SlispCompiler.Correctness.FullImageEvalEntryLiveBiosEvents
import SlispCompiler.Correctness.FullImageNativeNilEvalLiveBiosEvents
import SlispCompiler.Correctness.FullImageDispatchMissRuntimeLiveBiosEvents
import SlispCompiler.Correctness.FullImageStackBoundaryWordFrame
import SlispCompiler.Correctness.FullImageEvconPredicateCallLiveBiosEvents
import SlispCompiler.Correctness.FullImageEvconReturnDispatchLiveBiosEvents
import SlispCompiler.Correctness.FullImageEvconSkipLiveBiosEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/- Actual current-source atom/finite Evcon execution.
Aided by Muse Spark and Codex. -/
theorem fullCompile_eval_ingress_guard_live_bios_events {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {environment : InterruptLifecycle.Environment Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    (ingress : FullImageEvalIngress) (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image) (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (boundary : FullImageStackBoundary before.bus.machine.arch)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (ingress.offset image))
    (nativeReserve : 15904≤reserve)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ target, ∃ final : InputControl.State Memory, ∃ events,
      lookupLabel image.labels (Full.dispatchLabel (List.range image.initialHeap.size))=.ok target ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps ingress.guardCount before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution ingress.guardCount before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 target ∧ final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧ final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  cases ingress with
  | patched => exact fullCompile_eval_patch_guard5_live_bios_events biosWorld profiles haltProfile waitProfile compiled pre entry boundary nativeReserve platform quiet
  | native => exact fullCompile_eval_guard_dispatch4_live_bios_events biosWorld profiles haltProfile waitProfile compiled pre entry boundary nativeReserve platform quiet

end SlispCompiler.Correctness
