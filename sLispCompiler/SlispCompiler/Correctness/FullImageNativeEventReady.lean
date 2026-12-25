import SlispCompiler.Correctness.FullImagePairlisPushResources

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086

/-- Instruction-boundary control contract independent of whether an actual
RAM refill retained the next opcode. Queue/cursor facts remain separate. -/
structure FullImageNativeEventReady (before final : InputControl.State Memory) : Prop where
  world : final.world=final.bus.machine.arch.memory
  inputs : final.inputs=before.inputs
  owner : final.bus.machine.busOwner=.cpu
  running : final.bus.machine.mode=.running
  noReset : final.inputs.reset=false
  previousReset : final.previousReset=false
  boundary : final.phase=.boundary
  idle : final.bus.cycleActive=false
  acknowledge : final.bus.acknowledge=none
  unlocked : final.bus.machine.locked=false
  noNmi : final.bus.machine.pending.nmi=false
  noIntr : final.inputs.intr=false
  noTrap : final.bus.machine.arch.flags.trap=false
  noGrant : BusControl.grantDecision final.bus final.inputs.hold=none
  decision : InterruptControl.chooseBoundary final.bus.machine.arch.flags final.bus.machine.pending final.bus.machine.recognition final.inputs.intr=.executeNext

theorem FullImageGcRecursiveEventQuiet.toNativeReady {before final : InputControl.State Memory}
    (pre : FullImageGcRecursiveEventQuiet before final) : FullImageNativeEventReady before final :=
  ⟨pre.world,pre.inputs,pre.owner,pre.running,pre.noReset,pre.previousReset,pre.boundary,pre.idle,pre.acknowledge,pre.unlocked,
    pre.noNmi,pre.noIntr,pre.noTrap,pre.noGrant,pre.decision⟩

theorem FullImagePairlisQueuedQuiet.toNativeReady {before final : InputControl.State Memory} {opcode : Byte} {entry cursor : Word}
    (pre : FullImagePairlisQueuedQuiet before final opcode entry cursor) : FullImageNativeEventReady before final :=
  ⟨pre.world,pre.inputs,pre.owner,pre.running,pre.noReset,pre.previousReset,pre.boundary,pre.idle,pre.acknowledge,pre.unlocked,
    pre.noNmi,pre.noIntr,pre.noTrap,pre.noGrant,pre.decision⟩

theorem FullImageNativeEventReady.fresh {before final : InputControl.State Memory}
    (pre : FullImageNativeEventReady before final) (queue : final.bus.machine.prefetch.bytes=[])
    (cursor : final.bus.machine.prefetch.nextOffset=final.bus.machine.arch.ip) : FullImageGcRecursiveEventQuiet before final :=
  ⟨pre.world,pre.inputs,queue,cursor,pre.owner,pre.running,pre.noReset,pre.previousReset,pre.boundary,pre.idle,pre.acknowledge,
    pre.unlocked,pre.noNmi,pre.noIntr,pre.noTrap,pre.noGrant,pre.decision⟩

theorem FullImageNativeEventReady.queued {before final : InputControl.State Memory} {opcode : Byte} {entry cursor : Word}
    (pre : FullImageNativeEventReady before final) (queue : final.bus.machine.prefetch.bytes=[opcode])
    (next : final.bus.machine.prefetch.nextOffset=cursor) (ip : final.bus.machine.arch.ip=entry) :
    FullImagePairlisQueuedQuiet before final opcode entry cursor :=
  ⟨pre.world,pre.inputs,queue,next,ip,pre.owner,pre.running,pre.noReset,pre.previousReset,pre.boundary,pre.idle,pre.acknowledge,
    pre.unlocked,pre.noNmi,pre.noIntr,pre.noTrap,pre.noGrant,pre.decision⟩

theorem FullImageNativeEventReady.trans {before middle final : InputControl.State Memory}
    (first : FullImageNativeEventReady before middle) (second : FullImageNativeEventReady middle final) : FullImageNativeEventReady before final :=
  {second with inputs := second.inputs.trans first.inputs}

end SlispCompiler.Correctness
