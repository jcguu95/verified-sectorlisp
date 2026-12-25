import SlispCompiler.Correctness.FullImageConsAllocationPairContinuation

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

structure FullImageConsAllocationQuiet (before final : InputControl.State Memory) : Prop where
  segments : final.bus.machine.arch.segments = before.bus.machine.arch.segments
  flags : final.bus.machine.arch.flags = before.bus.machine.arch.flags
  ax : final.bus.machine.arch.regs .ax = before.bus.machine.arch.regs .ax
  bx : final.bus.machine.arch.regs .bx = before.bus.machine.arch.regs .bx
  sp : final.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp
  world : final.world = final.bus.machine.arch.memory
  inputs : final.inputs = before.inputs
  owner : final.bus.machine.busOwner = .cpu
  running : final.bus.machine.mode = .running
  noReset : final.inputs.reset = false
  reset : final.previousReset = false
  phase : final.phase = .boundary
  idle : final.bus.cycleActive = false
  ack : final.bus.acknowledge = none
  unlocked : final.bus.machine.locked = false
  nmi : final.bus.machine.pending.nmi = false
  intr : final.inputs.intr = false
  trap : final.bus.machine.arch.flags.trap = false
  grant : BusControl.grantDecision final.bus final.inputs.hold = none
  decision : InterruptControl.chooseBoundary final.bus.machine.arch.flags final.bus.machine.pending final.bus.machine.recognition final.inputs.intr = .executeNext

theorem fullImageCons_allocation_pair_quiet (kind : FullImageConsAllocationPairKind) (queued : Bool) (target : Nat)
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (owner : before.bus.machine.busOwner = .cpu) (noReset : before.inputs.reset = false) (previousReset : before.previousReset = false)
    (boundary : before.phase = .boundary) (idle : before.bus.cycleActive = false) (ack : before.bus.acknowledge = none)
    (unlocked : before.bus.machine.locked = false) (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false) (noTrap : before.bus.machine.arch.flags.trap = false) :
    FullImageConsAllocationQuiet before (fullImageConsAllocationPairReturned kind queued target profiles before) := by
  obtain ⟨_,segments,flags,memory,_,world,inputs⟩ := fullImageCons_allocation_pair_returned_frame kind queued target profiles before
  obtain ⟨ownerEq,running,resetEq,phaseEq,idleEq,ackEq,lock,nmiEq⟩ := fullImageCons_allocation_pair_returned_control kind queued target profiles before
  exact {
    segments := segments,flags := flags
    ax := by rw [fullImageCons_allocation_pair_returned_arch];cases kind <;> rfl
    bx := by rw [fullImageCons_allocation_pair_returned_arch];cases kind <;> rfl
    sp := by rw [fullImageCons_allocation_pair_returned_arch];cases kind <;> rfl
    world := world.trans memory.symm,inputs := inputs,owner := ownerEq.trans owner,running := running
    noReset := (congrArg Inputs.reset inputs).trans noReset,reset := resetEq.trans previousReset,phase := phaseEq.trans boundary
    idle := idleEq.trans idle,ack := ackEq.trans ack,unlocked := lock,nmi := nmiEq.trans noNmi
    intr := (congrArg Inputs.intr inputs).trans noIntr,trap := (congrArg SectorLisp.X86.Flags.trap flags).trans noTrap
    grant := fullImageCons_allocation_pair_returned_noGrant kind queued target profiles before unlocked noGrant
    decision := fullImageCons_allocation_pair_returned_decision kind queued target profiles before noNmi noIntr noTrap }

end SlispCompiler.Correctness
