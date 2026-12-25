import SlispCompiler.Correctness.FullImageConsReturnedCpuSteps
import SlispCompiler.Correctness.FullImageConsPatchResources
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
open SectorLisp.Intel8086
/-- Successful compilation resolves native label6; actual JMP240 constructs
that fresh native guard entry with all original source/caller resources. -/
theorem fullCompile_cons_patch_common_cpu_events {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State SectorLisp.X86.Memory}
    {limit reserve : Nat} {localEnvironment : Ptr} {environment : InterruptLifecycle.Environment SectorLisp.X86.Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (entry : before.bus.machine.arch.ip = 240)
    (platform : environment.platform = OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ target final event,
      lookupLabel image.labels 6 = .ok target ∧ target+6 ≤ 65536 ∧
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      final.bus.machine.arch.ip = BitVec.ofNat 16 target ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageNativeJumpFrame before final := by
  obtain ⟨target,found,bound,bytes⟩ := fullCompile_nativeConsGuardBranchCode compiled
  obtain ⟨final,event,run,core,ip,queue,cursor,frame⟩ :=
    fullCompile_cons_patch_event_execution profiles haltProfile waitProfile compiled pre.runtimeWrites pre.codeSegment found entry
      quiet.queue (quiet.cursor.trans entry) quiet.owner platform quiet.world quiet.running quiet.noReset quiet.previousReset
      quiet.boundary quiet.idle quiet.acknowledge quiet.decision quiet.unlocked quiet.noGrant quiet.noNmi quiet.noIntr quiet.noTrap
  have cpu := fullImage_native_cpu_step_restrict (fullCompile_cons_patch_returned_cpu profiles before compiled pre.runtimeWrites pre.codeSegment found entry) core
  have common := pre.native_jump_frame frame
  have guardBound := (fullCompile_cons_guard_code (machine := final.bus.machine) compiled common.nativeCode common.codeSegment found).1
  have resumed : FullImageGcRecursiveEventQuiet before final := {
    world := frame.world.trans frame.memory.symm,inputs := frame.inputs,queue := queue,cursor := cursor,
    owner := frame.owner.trans quiet.owner,running := frame.running,
    noReset := by rw [frame.inputs];exact quiet.noReset,previousReset := frame.reset.trans quiet.previousReset,
    boundary := frame.phase.trans quiet.boundary,idle := frame.idle.trans quiet.idle,acknowledge := frame.ack.trans quiet.acknowledge,
    unlocked := frame.unlocked,noNmi := frame.nmi.trans quiet.noNmi,noIntr := by rw [frame.inputs];exact quiet.noIntr,
    noTrap := (congrArg SectorLisp.X86.Flags.trap frame.flags).trans quiet.noTrap,noGrant := frame.grant,decision := frame.decision }
  exact ⟨target,final,event,found,guardBound,run,cpu,common,ip,resumed,frame⟩

end SlispCompiler.Correctness
