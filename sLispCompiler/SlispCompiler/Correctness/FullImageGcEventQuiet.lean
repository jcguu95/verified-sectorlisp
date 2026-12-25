import SlispCompiler.Correctness.FullImageGcRetEventBridge

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086

/-- Dispatcher resources required to resume the recursive caller. Memory and
register frames belong to the source/architecture post, so this also applies
to fresh branches that allocate heap cells. -/
structure FullImageGcRecursiveEventQuiet (before final : InputControl.State Memory) : Prop where
  world : final.world = final.bus.machine.arch.memory
  inputs : final.inputs = before.inputs
  queue : final.bus.machine.prefetch.bytes = []
  cursor : final.bus.machine.prefetch.nextOffset = final.bus.machine.arch.ip
  owner : final.bus.machine.busOwner = .cpu
  running : final.bus.machine.mode = .running
  noReset : final.inputs.reset = false
  previousReset : final.previousReset = false
  boundary : final.phase = .boundary
  idle : final.bus.cycleActive = false
  acknowledge : final.bus.acknowledge = none
  unlocked : final.bus.machine.locked = false
  noNmi : final.bus.machine.pending.nmi = false
  noIntr : final.inputs.intr = false
  noTrap : final.bus.machine.arch.flags.trap = false
  noGrant : BusControl.grantDecision final.bus final.inputs.hold = none
  decision : InterruptControl.chooseBoundary final.bus.machine.arch.flags
    final.bus.machine.pending final.bus.machine.recognition final.inputs.intr = .executeNext

end SlispCompiler.Correctness
