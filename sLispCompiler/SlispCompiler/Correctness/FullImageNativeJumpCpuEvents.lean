import SlispCompiler.Correctness.FullImageNativeJumpContinuation
import SlispCompiler.Correctness.FullImageNativeGateCpuSteps
import SlispCompiler.Correctness.FullImageConsCpuCertificates
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
theorem fullImage_native_jump_cpu_event_execution {image : Image} (queued : Bool)
    {site target : Nat} {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (loaded : NativeGcRelativeJumpLoaded image before.bus.machine.arch site target)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (fixed : before.bus.machine.arch.segments .cs = 0x2000) (bound : site+3 ≤ 65536)
    (entry : before.bus.machine.arch.ip = BitVec.ofNat 16 site)
    (queue : before.bus.machine.prefetch.bytes = if queued then [0xe9] else [])
    (next : before.bus.machine.prefetch.nextOffset = BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued = true → site % 2 = 1) (owner : before.bus.machine.busOwner = .cpu)
    (platform : environment.platform = OperandBus.ramPlatform) (coherent : before.world = before.bus.machine.arch.memory)
    (running : before.bus.machine.mode = .running) (noReset : before.inputs.reset = false)
    (previousReset : before.previousReset = false) (boundary : before.phase = .boundary)
    (idle : before.bus.cycleActive = false) (noAcknowledge : before.bus.acknowledge = none)
    (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags before.bus.machine.pending before.bus.machine.recognition before.inputs.intr = .executeNext)
    (unlocked : before.bus.machine.locked = false) (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false) (noTrap : before.bus.machine.arch.flags.trap = false) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 1 before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch.ip = BitVec.ofNat 16 target ∧ final.bus.machine.prefetch.bytes = [] ∧
      final.bus.machine.prefetch.nextOffset = final.bus.machine.arch.ip ∧ FullImageNativeJumpFrame before final := by
  obtain ⟨final,events,run,core,ip,queue,cursor,frame⟩ := fullImage_native_jump_event_execution queued profiles haltProfile waitProfile loaded cs fixed bound entry
    queue next oddQueued owner platform coherent running noReset previousReset boundary idle noAcknowledge decision unlocked noGrant noNmi noIntr noTrap
  have cpu := fullImageConsCpu_single_restrict (fullImage_native_jump_target_cpu loaded cs bound entry) core
  exact ⟨final,events,run,cpu,ip,queue,cursor,frame⟩
end SlispCompiler.Correctness
