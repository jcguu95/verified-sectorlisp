import SlispCompiler.Correctness.FullImageConsReturnedCpuSteps
import SlispCompiler.Correctness.FullImageConsAllocationJumpEvents
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
/-- Actual fresh or naturally retainedE9 fetch, retirement and Core action
land at246 and preserve every existing data/stack/control frame. -/
theorem fullCompile_cons_allocation_jump_cpu_event_execution {text : String} {image : Image} {target : Nat}
    (queued : Bool) {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment) (found : lookupLabel image.labels 6 = .ok target)
    (entry : before.bus.machine.arch.ip = BitVec.ofNat 16 (target+30))
    (queue : before.bus.machine.prefetch.bytes = if queued then [0xe9] else [])
    (next : before.bus.machine.prefetch.nextOffset = BitVec.ofNat 16 (target+30+(if queued then 1 else 0)))
    (oddQueued : queued = true → (target+30)%2 = 1) (owner : before.bus.machine.busOwner = .cpu)
    (platform : environment.platform = OperandBus.ramPlatform) (coherent : before.world = before.bus.machine.arch.memory)
    (running : before.bus.machine.mode = .running) (noReset : before.inputs.reset = false) (previousReset : before.previousReset = false)
    (boundary : before.phase = .boundary) (idle : before.bus.cycleActive = false) (noAcknowledge : before.bus.acknowledge = none)
    (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags before.bus.machine.pending before.bus.machine.recognition before.inputs.intr = .executeNext)
    (unlocked : before.bus.machine.locked = false) (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false) (noTrap : before.bus.machine.arch.flags.trap = false) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 1 before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch.ip = 246 ∧ final.bus.machine.prefetch.bytes = [] ∧
      final.bus.machine.prefetch.nextOffset = 246 ∧ FullImageNativeJumpFrame before final := by
  obtain ⟨bound,loaded⟩ := fullCompile_cons_allocation_jump_loaded compiled code found
  have fixed : before.bus.machine.arch.segments .cs = 0x2000 := by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  obtain ⟨final,events,run,core,ip,queue,cursor,frame⟩ := fullImage_native_jump_event_execution queued profiles haltProfile waitProfile
    loaded cs fixed (by omega) entry queue next oddQueued owner platform coherent running noReset previousReset boundary idle noAcknowledge
    decision unlocked noGrant noNmi noIntr noTrap
  have cpu := fullImageConsCpu_single_restrict (fullImage_native_relative_jump_cpu loaded cs entry) core
  exact ⟨final,events,run,cpu,ip,queue,cursor.trans ip,frame⟩

end SlispCompiler.Correctness
