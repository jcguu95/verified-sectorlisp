import SlispCompiler.Correctness.FullImageAssocEnterResources
import SlispCompiler.Correctness.FullImageEvalEntryLiveBiosEvents
import SlispCompiler.Correctness.FullImageNativeNilEvalLiveBiosEvents
import SlispCompiler.Correctness.FullImageDispatchMissRuntimeLiveBiosEvents
import SlispCompiler.Correctness.FullImageStackBoundaryWordFrame
import SlispCompiler.Correctness.FullImageEvconPredicateCallLiveBiosEvents
import SlispCompiler.Correctness.FullImageEvconReturnDispatchLiveBiosEvents
import SlispCompiler.Correctness.FullImageEvconSkipLiveBiosEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/- Actual current-source atom/finite Evcon execution.
Aided by Muse Spark and Codex. -/
theorem fullCompile_assoc_enter_source_live_events {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : SectorLisp.Intel8086.InputControl.State Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    {environment : SectorLisp.Intel8086.InterruptLifecycle.Environment Memory}
    (profiles : SectorLisp.Intel8086.ExecutionData.Profiles)
    (haltProfile : SectorLisp.Intel8086.InputControl.HaltTrapProfile) (waitProfile : SectorLisp.Intel8086.InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image) (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (entry : before.bus.machine.arch.ip=374)
    (platform : environment.platform=SectorLisp.Intel8086.OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final event,
      SectorLisp.Intel8086.RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch.ip=376 ∧ final.bus.machine.arch.regs .si=encodePtr localEnvironment ∧
      (∀ reg,reg≠Reg.si → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      (∀ offset : Word,loadWord final.bus.machine.arch .ss offset=loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨run,core⟩ := fullCompile_assoc_enter_events profiles haltProfile waitProfile compiled pre.runtimeWrites pre.codeSegment entry platform quiet
  refine ⟨fullImageAssocEnterReturned profiles before,_,run,core,?_,pre.environmentWord,?_,
    fullImage_assoc_enter_resources pre,fullImage_assoc_enter_caller_word _,fullImage_assoc_enter_quiet profiles before entry quiet⟩
  · change before.bus.machine.arch.ip+2=(376 : Word)
    rw [entry];rfl
  · intro reg distinct
    change (if reg=Reg.si then before.bus.machine.arch.regs .dx else before.bus.machine.arch.regs reg)=_
    rw [if_neg distinct]

end SlispCompiler.Correctness
