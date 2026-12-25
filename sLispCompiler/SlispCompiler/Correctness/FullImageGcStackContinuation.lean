import SlispCompiler.Correctness.FullImageGcEventQuiet

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

theorem fullImageGcPopReturned_decision (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false)
    (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageGcPopReturned profiles before).bus.machine.arch.flags
      (fullImageGcPopReturned profiles before).bus.machine.pending
      (fullImageGcPopReturned profiles before).bus.machine.recognition
      (fullImageGcPopReturned profiles before).inputs.intr = .executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImageGcPopReturned,InputControl.afterInstruction,fullImageGcPopRetired,
      ExecutionPhases.retire,fullImageGcPopData,ExecutionPhases.begin,ExecutionData.beginInstruction,
      fullImageGcPopConsumed,Prefetch.consume,fullImageGcPopDecoded,fullImageGcPopArch,
      Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,
      Retirement.trapAt,SectorLisp.X86.execute,SectorLisp.X86.setReg,SectorLisp.X86.setIp,
      InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

theorem fullImageGcPopReturned_noGrant (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageGcPopReturned profiles before).bus
      (fullImageGcPopReturned profiles before).inputs.hold = none := by
  simpa [BusControl.grantDecision,fullImageGcPopReturned,InputControl.afterInstruction,
    fullImageGcPopRetired,ExecutionPhases.retire,fullImageGcPopDecoded,Retirement.finishData,
    Retirement.needsQueueReset,fullImageGcPopData,ExecutionPhases.begin,ExecutionData.beginInstruction,
    fullImageGcPopConsumed,Prefetch.consume,unlocked] using noGrant

theorem fullImageGcRetReturned_decision (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageGcRetReturned profiles before).bus.machine.arch.flags
      (fullImageGcRetReturned profiles before).bus.machine.pending
      (fullImageGcRetReturned profiles before).bus.machine.recognition
      (fullImageGcRetReturned profiles before).inputs.intr = .executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImageGcRetReturned,InputControl.afterInstruction,fullImageGcRetRetired,
      ExecutionPhases.retire,fullImageGcRetData,ExecutionPhases.begin,ExecutionData.beginInstruction,
      fullImageGcRetConsumed,fullImageGcRetDecoded,fullImageGcRetArch,Retirement.finishData,
      Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,Retirement.trapAt,
      Prefetch.reinitialize,SectorLisp.X86.execute,SectorLisp.X86.setReg,SectorLisp.X86.setIp,
      InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

theorem fullImageGcRetReturned_noGrant (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageGcRetReturned profiles before).bus
      (fullImageGcRetReturned profiles before).inputs.hold = none := by
  simpa [BusControl.grantDecision,fullImageGcRetReturned,InputControl.afterInstruction,
    fullImageGcRetRetired,ExecutionPhases.retire,fullImageGcRetDecoded,Retirement.finishData,
    Retirement.needsQueueReset,Prefetch.reinitialize,fullImageGcRetData,ExecutionPhases.begin,
    ExecutionData.beginInstruction,fullImageGcRetConsumed,unlocked] using noGrant

/-- The neighboring POP and RET share the actual stack reads and one
event witness. The return destination is read from RAM, not a premise. -/
theorem fullCompile_gc_pop_ret_event_execution {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = 467)
    (queued : before.bus.machine.prefetch.bytes = [0x5a])
    (next : before.bus.machine.prefetch.nextOffset = 468) (owner : before.bus.machine.busOwner = .cpu)
    (platform : environment.platform = OperandBus.ramPlatform)
    (coherent : before.world = before.bus.machine.arch.memory)
    (running : before.bus.machine.mode = .running)
    (noReset : before.inputs.reset = false) (previousReset : before.previousReset = false)
    (boundary : before.phase = .boundary) (idle : before.bus.cycleActive = false)
    (noAcknowledge : before.bus.acknowledge = none)
    (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags
      before.bus.machine.pending before.bus.machine.recognition before.inputs.intr = .executeNext)
    (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none)
    (noNmi : before.bus.machine.pending.nmi = false)
    (noIntr : before.inputs.intr = false) (noTrap : before.bus.machine.arch.flags.trap = false) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before)
        events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch = SectorLisp.X86.execute .ret 1
        (SectorLisp.X86.execute (.pop .dx) 1 before.bus.machine.arch) ∧
      final.world = before.world ∧ final.inputs = before.inputs ∧
      final.bus.machine.arch.regs .dx = fullImageGcStackWord before.bus.machine.arch ∧
      final.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp + 4 ∧
      final.bus.machine.arch.ip = SectorLisp.X86.read16 before.bus.machine.arch.memory
        (SectorLisp.X86.physical (before.bus.machine.arch.segments .ss)
          (before.bus.machine.arch.regs .sp + 2)) ∧
      final.bus.machine.prefetch.bytes = [] ∧
      final.bus.machine.prefetch.nextOffset = final.bus.machine.arch.ip ∧
      final.bus.machine.arch.memory = before.bus.machine.arch.memory ∧
      final.bus.machine.arch.flags = before.bus.machine.arch.flags ∧
      final.bus.machine.arch.segments = before.bus.machine.arch.segments ∧
      RuntimePatchesLoaded image final.bus.machine.arch ∧
      FullImageGcRecursiveEventQuiet before final := by
  let middle := fullImageGcPopReturned profiles before
  let final := fullImageGcRetReturned profiles middle
  have popStep := fullImageGc_pop_event_step profiles haltProfile waitProfile queued owner platform
    coherent running noReset previousReset boundary idle noAcknowledge decision noGrant
  have middleRuntime : RuntimePatchesLoaded image middle.bus.machine.arch := runtime
  have middleEntry : middle.bus.machine.arch.ip = 468 := by
    change before.bus.machine.arch.ip + 1 = 468
    rw [entry]
    rfl
  have middleCoherent : middle.world = middle.bus.machine.arch.memory := rfl
  have middleDecision := fullImageGcPopReturned_decision profiles before noNmi noIntr noTrap
  have middleGrant := fullImageGcPopReturned_noGrant profiles before unlocked noGrant
  have retStep := fullCompile_gc_ret_event_step (before := middle) profiles haltProfile waitProfile
    compiled middleRuntime cs rfl next owner platform middleCoherent rfl noReset previousReset
    boundary idle noAcknowledge middleDecision middleGrant
  have popCore := fullCompile_gc_pop_returned_core profiles before compiled runtime cs entry
  have retCore := fullCompile_gc_ret_returned_core profiles middle compiled middleRuntime cs middleEntry
  have both : SectorLisp.X86.ArchitectureCore.Steps 2 before.bus.machine.arch final.bus.machine.arch :=
    .succ popCore (.succ retCore (.zero _))
  have sp : final.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp + 4 := by
    change (before.bus.machine.arch.regs .sp + 2) + 2 = _
    rw [BitVec.add_assoc]
    rfl
  have dx : final.bus.machine.arch.regs .dx = fullImageGcStackWord before.bus.machine.arch := rfl
  have finalQuiet : FullImageGcRecursiveEventQuiet before final :=
    ⟨rfl,rfl,rfl,rfl,owner,rfl,noReset,previousReset,boundary,idle,noAcknowledge,rfl,noNmi,noIntr,noTrap,
      fullImageGcRetReturned_noGrant profiles middle rfl middleGrant,
      fullImageGcRetReturned_decision profiles middle noNmi noIntr noTrap⟩
  exact ⟨final,_,RunControl.Steps.next popStep (RunControl.Steps.next retStep (.refl _)),
    both,rfl,coherent.symm,rfl,dx,sp,rfl,rfl,rfl,rfl,rfl,rfl,middleRuntime,finalQuiet⟩

end SlispCompiler.Correctness
