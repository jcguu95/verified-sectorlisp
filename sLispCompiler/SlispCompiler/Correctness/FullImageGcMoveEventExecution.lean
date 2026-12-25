import SlispCompiler.Correctness.FullImageGcPrepContinuation

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- The complete eight-instruction GC move tail has one actual event
execution, not independently assumed instruction histories. -/
theorem fullCompile_gc_move8_event_execution {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = 455)
    (queued : before.bus.machine.prefetch.bytes = [0x89])
    (next : before.bus.machine.prefetch.nextOffset = 456)
    (owner : before.bus.machine.busOwner = .cpu)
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
    (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false)
    (forward : before.bus.machine.arch.flags.direction = false)
    (ds : before.bus.machine.arch.segments .ds = 0x7c0)
    (es : before.bus.machine.arch.segments .es = 0x7c0)
    (sourceBound : ((SectorLisp.X86.gcMovePrep3 before.bus.machine.arch).regs .si).toNat +
      ((SectorLisp.X86.gcMovePrep3 before.bus.machine.arch).regs .cx).toNat < 65536)
    (destinationBound : ((SectorLisp.X86.gcMovePrep3 before.bus.machine.arch).regs .di).toNat +
      ((SectorLisp.X86.gcMovePrep3 before.bus.machine.arch).regs .cx).toNat < 65536) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before)
        events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 8 before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch = SectorLisp.X86.gcMove4 (SectorLisp.X86.gcMovePrep4 before.bus.machine.arch) ∧
      final.world = (SectorLisp.X86.gcMove4 (SectorLisp.X86.gcMovePrep4 before.bus.machine.arch)).memory ∧
      final.inputs = before.inputs ∧ final.bus.machine.prefetch.bytes = [] ∧
      final.bus.machine.prefetch.nextOffset = final.bus.machine.arch.ip ∧
      RuntimePatchesLoaded image final.bus.machine.arch ∧
      FullImageGcRecursiveEventQuiet before final := by
  let middle := fullImageGcPrep3Returned profiles before
  obtain ⟨events,trace,core,arch,queue,cursor,middleEntry,inputs,world,runtimeMiddle,
      grantMiddle,decisionMiddle⟩ := fullCompile_gc_prep3_event_execution
    profiles haltProfile waitProfile compiled runtime cs entry queued next owner platform coherent
    running noReset previousReset boundary idle noAcknowledge decision unlocked noGrant noNmi noIntr noTrap
  have sourceMiddle : (middle.bus.machine.arch.regs .si).toNat +
      (middle.bus.machine.arch.regs .cx).toNat < 65536 := by
    rw [arch]
    exact sourceBound
  have destinationMiddle : (middle.bus.machine.arch.regs .di).toNat +
      (middle.bus.machine.arch.regs .cx).toNat < 65536 := by
    rw [arch]
    exact destinationBound
  obtain ⟨final,tailEvents,tailTrace,tailCore,tailArch,tailWorld,tailInputs,tailIp,
      tailQueue,tailCursor,tailMemory,runtimeFinal,tailQuiet⟩ :=
    fullCompile_gc_cmp_rep_mov_pop_ret_event_execution (before := middle)
      profiles haltProfile waitProfile compiled runtimeMiddle cs middleEntry queue cursor owner
      platform rfl rfl noReset previousReset boundary idle noAcknowledge decisionMiddle rfl
      grantMiddle noNmi noIntr noTrap forward ds es sourceMiddle destinationMiddle
  have finalArch : final.bus.machine.arch =
      SectorLisp.X86.gcMove4 (SectorLisp.X86.gcMovePrep4 before.bus.machine.arch) := by
    rw [tailArch,arch]
    rfl
  have finalWorld : final.world =
      (SectorLisp.X86.gcMove4 (SectorLisp.X86.gcMovePrep4 before.bus.machine.arch)).memory := by
    rw [← finalArch]
    exact tailMemory.symm
  exact ⟨final,_,RunControl.steps_trans trace tailTrace,
    fullImageGcArchitectureCore_steps_trans core tailCore,finalArch,finalWorld,
    tailInputs.trans inputs,tailQueue,tailCursor,runtimeFinal,{ tailQuiet with inputs := tailQuiet.inputs.trans inputs }⟩

end SlispCompiler.Correctness
