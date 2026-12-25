import SlispCompiler.Correctness.FullImageGcRouteJumpCode
import SlispCompiler.Correctness.FullImageGcCallerDiBranchEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- Frames from actual jump execution, including the next quiet dispatcher
boundary. No successful history is encoded in this record. -/
structure FullImageNativeJumpFrame (before final : InputControl.State Memory) : Prop where
  regs : final.bus.machine.arch.regs = before.bus.machine.arch.regs
  segments : final.bus.machine.arch.segments = before.bus.machine.arch.segments
  memory : final.bus.machine.arch.memory = before.bus.machine.arch.memory
  flags : final.bus.machine.arch.flags = before.bus.machine.arch.flags
  world : final.world = before.bus.machine.arch.memory
  inputs : final.inputs = before.inputs
  stackWord : ∀ offset : Word, SectorLisp.X86.loadWord final.bus.machine.arch .ss offset = SectorLisp.X86.loadWord before.bus.machine.arch .ss offset
  returnWord : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp) = SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp)
  owner : final.bus.machine.busOwner = before.bus.machine.busOwner
  running : final.bus.machine.mode = .running
  reset : final.previousReset = before.previousReset
  phase : final.phase = before.phase
  idle : final.bus.cycleActive = before.bus.cycleActive
  ack : final.bus.acknowledge = before.bus.acknowledge
  unlocked : final.bus.machine.locked = false
  nmi : final.bus.machine.pending.nmi = before.bus.machine.pending.nmi
  grant : BusControl.grantDecision final.bus final.inputs.hold = none
  decision : InterruptControl.chooseBoundary final.bus.machine.arch.flags final.bus.machine.pending final.bus.machine.recognition final.inputs.intr = .executeNext

theorem FullImageNativeJumpFrame.trans {before middle final : InputControl.State Memory}
    (first : FullImageNativeJumpFrame before middle) (second : FullImageNativeJumpFrame middle final) :
    FullImageNativeJumpFrame before final := by
  refine {
    regs := second.regs.trans first.regs
    segments := second.segments.trans first.segments
    memory := second.memory.trans first.memory
    flags := second.flags.trans first.flags
    world := second.world.trans first.memory
    inputs := second.inputs.trans first.inputs
    stackWord := fun offset => (second.stackWord offset).trans (first.stackWord offset)
    returnWord := second.returnWord.trans first.returnWord
    owner := second.owner.trans first.owner
    running := second.running
    reset := second.reset.trans first.reset
    phase := second.phase.trans first.phase
    idle := second.idle.trans first.idle
    ack := second.ack.trans first.ack
    unlocked := second.unlocked
    nmi := second.nmi.trans first.nmi
    grant := second.grant
    decision := second.decision
  }

theorem fullImage_native_jump_event_execution {image : Image} (queued : Bool)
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
      SectorLisp.X86.ArchitectureCore.Steps 1 before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch.ip = BitVec.ofNat 16 target ∧ final.bus.machine.prefetch.bytes = [] ∧
      final.bus.machine.prefetch.nextOffset = final.bus.machine.arch.ip ∧ FullImageNativeJumpFrame before final := by
  let displacement : Word := BitVec.ofNat 16 (target+65536-(site+3))
  let final := fullImageNearJumpReturned profiles displacement before
  have bytes := fullImage_native_jump_bytes_of_loaded loaded cs
  have step := fullImage_native_jump_event_step queued profiles haltProfile waitProfile bytes fixed bound queue next oddQueued owner
    platform coherent running noReset previousReset boundary idle noAcknowledge decision
  rw [fullImage_native_jump_returned_eq] at step
  have core := fullImage_native_jump_returned_core queued profiles site target before loaded cs entry
  have ip := fullImage_native_jump_returned_ip queued profiles site target before bound entry
  rw [fullImage_native_jump_returned_eq] at core ip
  obtain ⟨queueEq,cursorEq,ipEq,regsEq,segmentsEq,memoryEq,flagsEq,worldEq,inputsEq⟩ := fullImageNearJump_returned_frame profiles displacement before
  obtain ⟨ownerEq,runningEq,resetEq,phaseEq,idleEq,ackEq,unlockedEq,nmiEq⟩ := fullImageNearJump_returned_control profiles displacement before
  have frame : FullImageNativeJumpFrame before final := {
    regs := regsEq, segments := segmentsEq, memory := memoryEq, flags := flagsEq, world := worldEq, inputs := inputsEq
    stackWord := fullImageNearJump_returned_stack_word profiles displacement before
    returnWord := fullImageNearJump_returned_return_word profiles displacement before
    owner := ownerEq, running := runningEq, reset := resetEq, phase := phaseEq, idle := idleEq, ack := ackEq
    unlocked := unlockedEq, nmi := nmiEq
    grant := fullImageNearJump_returned_noGrant profiles displacement before unlocked noGrant
    decision := fullImageNearJump_returned_decision profiles displacement before noNmi noIntr noTrap }
  exact ⟨final,_,RunControl.Steps.next step (.refl _),.succ core (.zero _),ip,queueEq,cursorEq.trans ipEq.symm,frame⟩

end SlispCompiler.Correctness
