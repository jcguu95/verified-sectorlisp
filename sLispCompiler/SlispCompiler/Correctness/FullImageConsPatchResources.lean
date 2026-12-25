import SlispCompiler.Correctness.FullImageConsPatchEvents
import SlispCompiler.Correctness.FullImageConsGuardFreshEntry
import SlispCompiler.Correctness.FullImageCallPre

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- A real control-only patch transports all common representations. -/
theorem FullImageCallPre.native_jump_frame {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before final : SectorLisp.Intel8086.InputControl.State Memory} {limit reserve : Nat} {environment : Ptr}
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve environment)
    (frame : FullImageNativeJumpFrame before final) :
    FullImageCallPre image semantic final.bus.machine.arch limit reserve environment := by
  have cx := congrFun frame.regs .cx
  have bp := congrFun frame.regs .bp
  have heap : MachineHeap final.bus.machine.arch semantic.eval.data.heap semantic.eval.data.next := by
    refine ⟨(congrFun frame.segments .ds).trans pre.representation.runtime.evaluation.heap.ds,
      pre.representation.runtime.evaluation.heap.capacity,cx.trans pre.representation.runtime.evaluation.heap.frontier,
      pre.representation.runtime.evaluation.heap.domain,pre.representation.runtime.evaluation.heap.children,?_⟩
    intro address car cdr found
    simpa only [MachineCell,loadWord,frame.memory,frame.segments] using pre.representation.runtime.evaluation.heap.encoded address car cdr found
  have atomic : AtomicFieldsRep semantic.eval.atomicFields final.bus.machine.arch semantic.eval.data.next := by
    intro symbol car cdr found
    simpa only [MachineCell,loadWord,frame.memory,frame.segments] using pre.representation.runtime.evaluation.atomic symbol car cdr found
  have evaluation : EvalMemoryRep semantic.eval final.bus.machine.arch :=
    ⟨heap,atomic,bp.trans pre.representation.runtime.evaluation.cache⟩
  have representation := runtime_spare_readonly_rep pre.representation evaluation frame.memory frame.segments
  have room : RuntimeStackRoom semantic final.bus.machine.arch limit reserve := by
    refine ⟨?_,?_,?_,?_⟩
    · rw [frame.regs];exact pre.room.lower
    · rw [frame.regs];exact pre.room.upper
    · rw [frame.regs];exact pre.room.spare
    · intro symbol car cdr found;rw [frame.regs];exact pre.room.atomic symbol car cdr found
  have native : CodeBytesLoaded image final.bus.machine.arch := by
    intro i byte member;rw [frame.memory];exact pre.nativeCode i byte member
  have runtime : RuntimePatchesLoaded image final.bus.machine.arch := by
    intro i byte member;rw [frame.memory];exact pre.runtimeWrites i byte member
  have patched : PatchedRuntimeCodeLoaded image final.bus.machine.arch := by
    obtain ⟨bytes,members,loaded⟩ := pre.patchedRuntime
    exact ⟨bytes,members,by intro i inside;rw [frame.memory];exact loaded i inside⟩
  exact fullImageCallPre_control_frame pre representation room native runtime patched frame.segments (congrFun frame.regs .bx)
    (congrArg (fun f => f.direction) frame.flags) (congrFun frame.regs .dx)

open SectorLisp.Intel8086
/-- Successful compilation resolves native label6; actual JMP240 constructs
that fresh native guard entry with all original source/caller resources. -/
theorem fullCompile_cons_patch_common_events {text : String} {image : Image}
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
      ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      final.bus.machine.arch.ip = BitVec.ofNat 16 target ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageNativeJumpFrame before final := by
  obtain ⟨target,found,bound,bytes⟩ := fullCompile_nativeConsGuardBranchCode compiled
  obtain ⟨final,event,run,core,ip,queue,cursor,frame⟩ :=
    fullCompile_cons_patch_event_execution profiles haltProfile waitProfile compiled pre.runtimeWrites pre.codeSegment found entry
      quiet.queue (quiet.cursor.trans entry) quiet.owner platform quiet.world quiet.running quiet.noReset quiet.previousReset
      quiet.boundary quiet.idle quiet.acknowledge quiet.decision quiet.unlocked quiet.noGrant quiet.noNmi quiet.noIntr quiet.noTrap
  have common := pre.native_jump_frame frame
  have guardBound := (fullCompile_cons_guard_code (machine := final.bus.machine) compiled common.nativeCode common.codeSegment found).1
  have resumed : FullImageGcRecursiveEventQuiet before final := {
    world := frame.world.trans frame.memory.symm,inputs := frame.inputs,queue := queue,cursor := cursor,
    owner := frame.owner.trans quiet.owner,running := frame.running,
    noReset := by rw [frame.inputs];exact quiet.noReset,previousReset := frame.reset.trans quiet.previousReset,
    boundary := frame.phase.trans quiet.boundary,idle := frame.idle.trans quiet.idle,acknowledge := frame.ack.trans quiet.acknowledge,
    unlocked := frame.unlocked,noNmi := frame.nmi.trans quiet.noNmi,noIntr := by rw [frame.inputs];exact quiet.noIntr,
    noTrap := (congrArg SectorLisp.X86.Flags.trap frame.flags).trans quiet.noTrap,noGrant := frame.grant,decision := frame.decision }
  exact ⟨target,final,event,found,guardBound,run,core,common,ip,resumed,frame⟩

end SlispCompiler.Correctness
