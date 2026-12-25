import SlispCompiler.Correctness.FullImageApplyDispatchPost
import SlispCompiler.Correctness.FullImageEvalApplyPrefixEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageEvalApplyDispatch5Returned (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) :=
  fullImageApplyDispatch2Returned auxiliary profiles (fullImageEvalApplyPrefixReturned profiles before)

/-- Actual435 XCHG,436 POP,437 CALL,334 TEST and336 JNS form one legal
full-image event trace. The true440 and complete runtime/caller resources
are retained, and the branch is computed from source function encoding
for every undefined AF. Neither Apply body nor return history is assumed. -/
theorem fullCompile_eval_apply_dispatch5_events
    {text : String} {image : Image} {environment : InterruptLifecycle.Environment Memory}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory} {limit reserve mark : Nat}
    {function values localEnvironment : Ptr}
    (auxiliary : Bool) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (entry : before.bus.machine.arch.ip = 435)
    (savedFunction : SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) = SectorLisp.X86.encodePtr function)
    (valuesWord : before.bus.machine.arch.regs .ax = SectorLisp.X86.encodePtr values)
    (functionBound : SectorLisp.X86.PtrInHeap semantic.eval.data.next function)
    (valuesBound : SectorLisp.X86.PtrInHeap semantic.eval.data.next values)
    (savedMark : SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp+2) = SectorLisp.X86.encodeCell mark)
    (savedEnvironment : SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp+4) = SectorLisp.X86.encodePtr localEnvironment)
    (upper : (before.bus.machine.arch.regs .sp).toNat+5 < 32768)
    (platform : environment.platform = OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary (fullImageEvalApplyDispatch5Returned auxiliary profiles before)) ∧
      SectorLisp.X86.ArchitectureCore.Steps 5 before.bus.machine.arch (fullImageEvalApplyDispatch5Returned auxiliary profiles before).bus.machine.arch ∧
      (fullImageEvalApplyDispatch5Returned auxiliary profiles before).bus.machine.arch = SectorLisp.X86.applyDispatch auxiliary (SectorLisp.X86.evalApplyPrep3 before.bus.machine.arch) ∧
      FullImageApplyDispatchPost image semantic before.bus.machine.arch (fullImageEvalApplyDispatch5Returned auxiliary profiles before).bus.machine.arch
        limit reserve function values localEnvironment mark ∧
      FullImageGcRecursiveEventQuiet before (fullImageEvalApplyDispatch5Returned auxiliary profiles before) := by
  obtain ⟨firstEvents,firstRun,firstCore,firstArch,firstPost,firstQuiet⟩ :=
    fullCompile_eval_apply_prefix_events profiles haltProfile waitProfile compiled pre entry savedFunction valuesWord
      functionBound valuesBound savedMark savedEnvironment upper platform quiet
  let middle := fullImageEvalApplyPrefixReturned profiles before
  obtain ⟨secondEvents,secondRun,secondCore,secondArch,secondPost,secondQuiet⟩ :=
    fullCompile_apply_dispatch2_events (before := middle) auxiliary profiles haltProfile waitProfile compiled firstPost
      platform {firstQuiet with inputs := rfl}
  have same : (fullImageEvalApplyDispatch5Returned auxiliary profiles before).bus.machine.arch =
      SectorLisp.X86.applyDispatch auxiliary (SectorLisp.X86.evalApplyPrep3 before.bus.machine.arch) := by
    exact secondArch.trans (congrArg (SectorLisp.X86.applyDispatch auxiliary) firstArch)
  exact ⟨_,RunControl.steps_trans firstRun secondRun,fullImageGcArchitectureCore_steps_trans firstCore secondCore,
    same,secondPost,{secondQuiet with inputs := rfl}⟩

end SlispCompiler.Correctness
