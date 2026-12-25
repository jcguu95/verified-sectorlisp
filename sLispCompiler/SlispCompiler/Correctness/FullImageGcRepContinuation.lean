import SlispCompiler.Correctness.FullImageGcMovEventBridge

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- The exact control frame produced by the constructed REP induction.
Only the architectural state is replaced before actual retirement. -/
def fullImageGcRepRetiredBus (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) (arch : ArchitecturalState) : BusControl.State :=
  { (fullImageGcRepStarted before).bus with
    machine := Retirement.finishData (.string .movs .byte)
      (fullImageGcRepStarted before).context.original
      { (fullImageGcRepStarted before).bus.machine with arch := arch }
      .completed profiles.trapSampling }

theorem fullImageGcRepRetiredBus_frame (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) (arch : ArchitecturalState) :
    (fullImageGcRepRetiredBus profiles before arch).machine.arch = arch ∧
    (fullImageGcRepRetiredBus profiles before arch).machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageGcRepRetiredBus profiles before arch).machine.mode = .running ∧
    (fullImageGcRepRetiredBus profiles before arch).machine.pending.nmi = before.bus.machine.pending.nmi ∧
    (fullImageGcRepRetiredBus profiles before arch).machine.pending.internal = none ∧
    (fullImageGcRepRetiredBus profiles before arch).machine.locked = false ∧
    (fullImageGcRepRetiredBus profiles before arch).machine.configuration = before.bus.machine.configuration ∧
    (fullImageGcRepRetiredBus profiles before arch).pendingRequest0 = before.bus.pendingRequest0 ∧
    (fullImageGcRepRetiredBus profiles before arch).pendingRequest1 = before.bus.pendingRequest1 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImageGcRepRetiredBus_noGrant (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) (arch : ArchitecturalState)
    (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageGcRepRetiredBus profiles before arch)
      before.inputs.hold = none := by
  simpa [BusControl.grantDecision,fullImageGcRepRetiredBus,fullImageGcRepStarted,
    RepeatControl.start,ExecutionData.beginInstruction,fullImageGcRepConsumed,
    Retirement.finishData,Retirement.needsQueueReset,unlocked] using noGrant

theorem fullImageGcRepRetiredBus_decision (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) (arch : ArchitecturalState)
    (noNmi : before.bus.machine.pending.nmi = false)
    (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false)
    (finalNoTrap : arch.flags.trap = false) :
    InterruptControl.chooseBoundary arch.flags
      (fullImageGcRepRetiredBus profiles before arch).machine.pending
      (fullImageGcRepRetiredBus profiles before arch).machine.recognition
      before.inputs.intr = .executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImageGcRepRetiredBus,fullImageGcRepStarted,RepeatControl.start,
      ExecutionData.beginInstruction,fullImageGcRepConsumed,Retirement.finishData,
      Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,
      Retirement.trapAt,InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap,finalNoTrap]

theorem fullImageGcMovReturned_decision (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false)
    (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageGcMovReturned profiles before).bus.machine.arch.flags
      (fullImageGcMovReturned profiles before).bus.machine.pending
      (fullImageGcMovReturned profiles before).bus.machine.recognition
      (fullImageGcMovReturned profiles before).inputs.intr = .executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImageGcMovReturned,InputControl.afterInstruction,fullImageGcMovRetired,
      ExecutionPhases.retire,fullImageGcMovData,ExecutionPhases.begin,ExecutionData.beginInstruction,
      fullImageGcPairConsumed,fullImageGcMovDecoded,fullImageGcMovArch,Retirement.finishData,
      Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,Retirement.trapAt,
      SectorLisp.X86.execute,SectorLisp.X86.writeOperand,SectorLisp.X86.setReg,SectorLisp.X86.setIp,
      InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

/-- Retain the exact final bus/control alongside the same architectural
and event execution witness. No successful continuation is a premise. -/
theorem fullCompile_gc_rep_queued_event_execution_control {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = 463)
    (queued : before.bus.machine.prefetch.bytes = [0xf3])
    (next : before.bus.machine.prefetch.nextOffset = 464) (owner : before.bus.machine.busOwner = .cpu)
    (platform : environment.platform = OperandBus.ramPlatform)
    (coherent : before.world = before.bus.machine.arch.memory)
    (running : before.bus.machine.mode = .running)
    (noReset : before.inputs.reset = false) (previousReset : before.previousReset = false)
    (boundary : before.phase = .boundary) (idle : before.bus.cycleActive = false)
    (noAcknowledge : before.bus.acknowledge = none)
    (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags
      before.bus.machine.pending before.bus.machine.recognition before.inputs.intr = .executeNext)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none)
    (forward : before.bus.machine.arch.flags.direction = false) :
    ∃ out events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before)
        events (.ordinary out) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch out.bus.machine.arch ∧
      out.bus.machine.arch = SectorLisp.X86.execute .repMovsb 2 before.bus.machine.arch ∧
      out.world = (SectorLisp.X86.execute .repMovsb 2 before.bus.machine.arch).memory ∧
      out.inputs = before.inputs ∧ out.bus.machine.prefetch.bytes = [0x89] ∧
      out.bus.machine.prefetch.nextOffset = 466 ∧
      out.bus.cycleActive = false ∧ out.bus.acknowledge = none ∧ out.phase = .boundary ∧
      out.bus = fullImageGcRepRetiredBus profiles before out.bus.machine.arch ∧
      out.previousReset = false := by
  have startStep := fullCompile_gc_rep_queued_started profiles haltProfile waitProfile compiled runtime cs
    queued next owner platform coherent running noReset previousReset boundary idle noAcknowledge decision
  have quiet := fullImageGcRepStarted_quiet owner idle noAcknowledge noGrant noReset coherent forward decision
  obtain ⟨out,events,trace,arch,world,inputs,prefetch,outIdle,outAcknowledge,outBoundary,bus,previousReset⟩ :=
    fullImageGcRep_execution_control profiles haltProfile waitProfile platform quiet rfl
  have archOut : out.bus.machine.arch = SectorLisp.X86.execute .repMovsb 2 before.bus.machine.arch := by
    rw [SectorLisp.X86.execute_repMovsb]
    exact arch
  have worldOut : out.world = (SectorLisp.X86.execute .repMovsb 2 before.bus.machine.arch).memory := by
    rw [SectorLisp.X86.execute_repMovsb]
    exact world
  have core : SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch out.bus.machine.arch := by
    rw [archOut]
    exact fullImageGcOriginal_core_step
      (fullCompile_gcCall_originalWindow compiled runtime (by decide) (by decide))
      cs entry (by decide) (by decide) (by intro suffix; rfl)
  exact ⟨out,_,RunControl.Steps.next startStep trace,core,archOut,worldOut,inputs,
    congrArg PrefetchQueue.bytes prefetch,congrArg PrefetchQueue.nextOffset prefetch,
    outIdle,outAcknowledge,outBoundary,bus,previousReset⟩

/-- Runtime-byte preservation and the exact REP control frame supply the
actual MOV continuation, rather than a success-history premise. -/
theorem fullCompile_gc_rep_mov_event_execution {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = 463)
    (queued : before.bus.machine.prefetch.bytes = [0xf3])
    (next : before.bus.machine.prefetch.nextOffset = 464) (owner : before.bus.machine.busOwner = .cpu)
    (platform : environment.platform = OperandBus.ramPlatform)
    (coherent : before.world = before.bus.machine.arch.memory)
    (running : before.bus.machine.mode = .running)
    (noReset : before.inputs.reset = false) (previousReset : before.previousReset = false)
    (boundary : before.phase = .boundary) (idle : before.bus.cycleActive = false)
    (noAcknowledge : before.bus.acknowledge = none)
    (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags
      before.bus.machine.pending before.bus.machine.recognition before.inputs.intr = .executeNext)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none)
    (forward : before.bus.machine.arch.flags.direction = false)
    (unlocked : before.bus.machine.locked = false)
    (noNmi : before.bus.machine.pending.nmi = false)
    (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false)
    (ds : before.bus.machine.arch.segments .ds = 0x7c0)
    (es : before.bus.machine.arch.segments .es = 0x7c0)
    (sourceBound : (before.bus.machine.arch.regs .si).toNat +
      (before.bus.machine.arch.regs .cx).toNat < 65536)
    (destinationBound : (before.bus.machine.arch.regs .di).toNat +
      (before.bus.machine.arch.regs .cx).toNat < 65536) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before)
        events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch = SectorLisp.X86.execute (.mov (.reg .cx) (.reg .di)) 2
        (SectorLisp.X86.execute .repMovsb 2 before.bus.machine.arch) ∧
      final.world = (SectorLisp.X86.execute .repMovsb 2 before.bus.machine.arch).memory ∧
      final.inputs = before.inputs ∧ final.bus.machine.prefetch.bytes = [0x5a] ∧
      final.bus.machine.prefetch.nextOffset = 468 ∧
      final.bus.cycleActive = false ∧ final.bus.acknowledge = none ∧ final.phase = .boundary ∧
      final.bus.machine.busOwner = .cpu ∧ final.bus.machine.mode = .running ∧
      final.previousReset = false ∧ RuntimePatchesLoaded image final.bus.machine.arch ∧
      BusControl.grantDecision final.bus final.inputs.hold = none ∧
      InterruptControl.chooseBoundary final.bus.machine.arch.flags final.bus.machine.pending
        final.bus.machine.recognition final.inputs.intr = .executeNext ∧
      final.bus.machine.locked = false ∧ final.bus.machine.pending.nmi = false ∧
      final.bus.machine.arch.flags.trap = false ∧ final.bus.machine.arch.ip = 467 ∧
      final.bus.machine.arch.segments = before.bus.machine.arch.segments := by
  obtain ⟨out,events,trace,repCore,arch,world,inputs,prefetch,cursor,outIdle,outAck,outBoundary,bus,previousReset⟩ :=
    fullCompile_gc_rep_queued_event_execution_control profiles haltProfile waitProfile compiled runtime cs
      entry queued next owner platform coherent running noReset previousReset boundary idle noAcknowledge
      decision noGrant forward
  have segments : out.bus.machine.arch.segments = before.bus.machine.arch.segments := by
    rw [arch,SectorLisp.X86.execute_repMovsb]
    exact SectorLisp.X86.repMovsbData_segments _
  have flags : out.bus.machine.arch.flags = before.bus.machine.arch.flags := by
    rw [arch,SectorLisp.X86.execute_repMovsb]
    exact SectorLisp.X86.repMovsbData_flags _
  have runtimeOut : RuntimePatchesLoaded image out.bus.machine.arch := by
    rw [arch]
    exact runtime.fullImage_gc_rep compiled forward ds es sourceBound destinationBound
  have csOut : out.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment := by
    rw [segments]
    exact cs
  have entryOut : out.bus.machine.arch.ip = 465 := by
    rw [arch,SectorLisp.X86.execute_repMovsb]
    change before.bus.machine.arch.ip + 2 = 465
    rw [entry]
    rfl
  have ownerOut : out.bus.machine.busOwner = .cpu := by
    rw [bus]
    exact owner
  have runningOut : out.bus.machine.mode = .running := by
    rw [bus]
    rfl
  have coherentOut : out.world = out.bus.machine.arch.memory := by
    rw [world,arch,SectorLisp.X86.execute_repMovsb]
  have resetOut : out.inputs.reset = false := by rw [inputs]; exact noReset
  have finalNoTrap : out.bus.machine.arch.flags.trap = false := by rw [flags]; exact noTrap
  have decisionOut : InterruptControl.chooseBoundary out.bus.machine.arch.flags
      out.bus.machine.pending out.bus.machine.recognition out.inputs.intr = .executeNext := by
    have pending := congrArg (fun b : BusControl.State => b.machine.pending) bus
    have recognition := congrArg (fun b : BusControl.State => b.machine.recognition) bus
    rw [pending,recognition,inputs]
    exact fullImageGcRepRetiredBus_decision profiles before out.bus.machine.arch
      noNmi noIntr noTrap finalNoTrap
  let final := fullImageGcMovReturned profiles out
  have movStep := fullCompile_gc_mov_event_step (before := out) profiles haltProfile waitProfile compiled
    runtimeOut csOut prefetch cursor ownerOut platform coherentOut runningOut resetOut previousReset
    outBoundary outIdle outAck decisionOut
  have movCore := fullCompile_gc_mov_returned_core profiles out compiled runtimeOut csOut entryOut
  have both : SectorLisp.X86.ArchitectureCore.Steps 2 before.bus.machine.arch final.bus.machine.arch :=
    .succ repCore (.succ movCore (.zero _))
  have finalArch : final.bus.machine.arch = SectorLisp.X86.execute (.mov (.reg .cx) (.reg .di)) 2
      (SectorLisp.X86.execute .repMovsb 2 before.bus.machine.arch) := by
    change SectorLisp.X86.execute (.mov (.reg .cx) (.reg .di)) 2 out.bus.machine.arch = _
    rw [arch]
  have runtimeFinal : RuntimePatchesLoaded image final.bus.machine.arch := runtimeOut
  have finalWorld : final.world = (SectorLisp.X86.execute .repMovsb 2 before.bus.machine.arch).memory :=
    coherentOut.symm.trans world
  have unlockedOut : out.bus.machine.locked = false := by rw [bus]; rfl
  have grantOut : BusControl.grantDecision out.bus out.inputs.hold = none := by
    rw [bus,inputs]
    exact fullImageGcRepRetiredBus_noGrant profiles before out.bus.machine.arch unlocked noGrant
  have grantFinal : BusControl.grantDecision final.bus final.inputs.hold = none := by
    simpa [BusControl.grantDecision,final,fullImageGcMovReturned,InputControl.afterInstruction,
      fullImageGcMovRetired,ExecutionPhases.retire,fullImageGcMovDecoded,Retirement.finishData,
      Retirement.needsQueueReset,fullImageGcMovData,ExecutionPhases.begin,
      ExecutionData.beginInstruction,fullImageGcPairConsumed,unlockedOut] using grantOut
  have nmiOut : out.bus.machine.pending.nmi = false := by rw [bus]; exact noNmi
  have intrOut : out.inputs.intr = false := by rw [inputs]; exact noIntr
  have finalDecision := fullImageGcMovReturned_decision profiles out nmiOut intrOut finalNoTrap
  have finalEntry : final.bus.machine.arch.ip = 467 := by
    change out.bus.machine.arch.ip + 2 = 467
    rw [entryOut]
    rfl
  exact ⟨final,_,RunControl.steps_trans trace (RunControl.Steps.next movStep (.refl _)),both,
    finalArch,finalWorld,inputs,rfl,rfl,outIdle,outAck,outBoundary,ownerOut,rfl,previousReset,
    runtimeFinal,grantFinal,finalDecision,rfl,nmiOut,finalNoTrap,finalEntry,segments⟩

/-- The compiler-patched CMP/REP/MOV sequence shares one constructed
execution, with actual queue provenance and derived continuation resources. -/
theorem fullCompile_gc_cmp_rep_mov_event_execution {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = 461)
    (queued : before.bus.machine.prefetch.bytes = [0x3c])
    (next : before.bus.machine.prefetch.nextOffset = 462)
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
    (sourceBound : (before.bus.machine.arch.regs .si).toNat +
      (before.bus.machine.arch.regs .cx).toNat < 65536)
    (destinationBound : (before.bus.machine.arch.regs .di).toNat +
      (before.bus.machine.arch.regs .cx).toNat < 65536) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before)
        events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch = SectorLisp.X86.execute (.mov (.reg .cx) (.reg .di)) 2
        (SectorLisp.X86.execute .repMovsb 2
          (SectorLisp.X86.execute (.aluByte .cmp .al (.immediate 0)) 2 before.bus.machine.arch)) ∧
      final.world = (SectorLisp.X86.execute .repMovsb 2
        (SectorLisp.X86.execute (.aluByte .cmp .al (.immediate 0)) 2 before.bus.machine.arch)).memory ∧
      final.inputs = before.inputs ∧ final.bus.machine.prefetch.bytes = [0x5a] ∧
      final.bus.machine.prefetch.nextOffset = 468 ∧
      final.bus.cycleActive = false ∧ final.bus.acknowledge = none ∧ final.phase = .boundary ∧
      final.bus.machine.busOwner = .cpu ∧ final.bus.machine.mode = .running ∧
      final.previousReset = false ∧ RuntimePatchesLoaded image final.bus.machine.arch ∧
      BusControl.grantDecision final.bus final.inputs.hold = none ∧
      InterruptControl.chooseBoundary final.bus.machine.arch.flags final.bus.machine.pending
        final.bus.machine.recognition final.inputs.intr = .executeNext ∧
      final.bus.machine.locked = false ∧ final.bus.machine.pending.nmi = false ∧
      final.bus.machine.arch.flags.trap = false ∧ final.bus.machine.arch.ip = 467 ∧
      final.bus.machine.arch.segments = before.bus.machine.arch.segments := by
  let middle := fullImageGcCmpReturned profiles before
  have cmpStep := fullCompile_gc_cmp_event_step profiles haltProfile waitProfile compiled runtime cs
    queued next owner platform coherent running noReset previousReset boundary idle noAcknowledge decision
  have middleEntry : middle.bus.machine.arch.ip = 463 := by
    change before.bus.machine.arch.ip + 2 = 463
    rw [entry]
    rfl
  have middleDecision := fullImageGc_cmp_returned_decision profiles before noNmi noIntr noTrap
  have middleGrant := fullImageGc_cmp_returned_noGrant profiles before unlocked noGrant
  obtain ⟨final,events,trace,both,arch,world,inputs,prefetch,cursor,outIdle,outAck,outBoundary,
      outOwner,outRunning,outReset,runtimeFinal,grantFinal,finalDecision,
      finalUnlocked,finalNoNmi,finalNoTrap,finalEntry,finalSegments⟩ :=
    fullCompile_gc_rep_mov_event_execution (before := middle) profiles haltProfile waitProfile
      compiled runtime cs middleEntry rfl rfl owner platform rfl rfl noReset previousReset
      boundary idle noAcknowledge middleDecision middleGrant forward rfl noNmi noIntr noTrap
      ds es sourceBound destinationBound
  have cmpCore := fullCompile_gc_cmp_returned_core profiles before compiled runtime cs entry
  have allCore : SectorLisp.X86.ArchitectureCore.Steps 3 before.bus.machine.arch final.bus.machine.arch :=
    .succ cmpCore both
  change final.bus.machine.arch = SectorLisp.X86.execute (.mov (.reg .cx) (.reg .di)) 2
    (SectorLisp.X86.execute .repMovsb 2 (fullImageGcCmpArch before.bus.machine.arch)) at arch
  change final.world = (SectorLisp.X86.execute .repMovsb 2
    (fullImageGcCmpArch before.bus.machine.arch)).memory at world
  rw [fullImageGc_cmp_arch] at arch world
  exact ⟨final,_,RunControl.Steps.next cmpStep trace,allCore,arch,world,inputs,prefetch,cursor,
    outIdle,outAck,outBoundary,outOwner,outRunning,outReset,runtimeFinal,grantFinal,finalDecision,
    finalUnlocked,finalNoNmi,finalNoTrap,finalEntry,finalSegments⟩

end SlispCompiler.Correctness
