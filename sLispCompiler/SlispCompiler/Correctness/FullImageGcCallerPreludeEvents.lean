import SlispCompiler.Correctness.FullImageGcCallerXchgEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

theorem fullImageGcCallerPopReturned_decision (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false)
    (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageGcCallerPopReturned profiles before).bus.machine.arch.flags
      (fullImageGcCallerPopReturned profiles before).bus.machine.pending
      (fullImageGcCallerPopReturned profiles before).bus.machine.recognition
      (fullImageGcCallerPopReturned profiles before).inputs.intr = .executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImageGcCallerPopReturned,InputControl.afterInstruction,fullImageGcCallerPopRetired,
      ExecutionPhases.retire,fullImageGcCallerPopData,ExecutionPhases.begin,ExecutionData.beginInstruction,
      fullImageGcCallerPopConsumed,Prefetch.consume,fullImageGcCallerPopDecoded,fullImageGcCallerPopArch,
      Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,
      Retirement.trapAt,SectorLisp.X86.execute,SectorLisp.X86.readOperand,SectorLisp.X86.writeOperand,SectorLisp.X86.setReg,SectorLisp.X86.setIp,
      InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

theorem fullImageGcCallerPopReturned_noGrant (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageGcCallerPopReturned profiles before).bus
      (fullImageGcCallerPopReturned profiles before).inputs.hold = none := by
  simpa [BusControl.grantDecision,fullImageGcCallerPopReturned,InputControl.afterInstruction,
    fullImageGcCallerPopRetired,ExecutionPhases.retire,fullImageGcCallerPopDecoded,Retirement.finishData,
    Retirement.needsQueueReset,fullImageGcCallerPopData,ExecutionPhases.begin,ExecutionData.beginInstruction,
    fullImageGcCallerPopConsumed,Prefetch.consume,unlocked] using noGrant

theorem fullImageGcCallerMovReturned_decision (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false)
    (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageGcCallerMovReturned profiles before).bus.machine.arch.flags
      (fullImageGcCallerMovReturned profiles before).bus.machine.pending
      (fullImageGcCallerMovReturned profiles before).bus.machine.recognition
      (fullImageGcCallerMovReturned profiles before).inputs.intr = .executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImageGcCallerMovReturned,InputControl.afterInstruction,fullImageGcCallerMovRetired,
      ExecutionPhases.retire,fullImageGcCallerMovData,ExecutionPhases.begin,ExecutionData.beginInstruction,
      fullImageGcPairConsumed,Prefetch.consume,fullImageGcCallerMovDecoded,fullImageGcCallerMovArch,
      Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,
      Retirement.trapAt,SectorLisp.X86.execute,SectorLisp.X86.readOperand,SectorLisp.X86.writeOperand,SectorLisp.X86.setReg,SectorLisp.X86.setIp,
      InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

theorem fullImageGcCallerMovReturned_noGrant (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageGcCallerMovReturned profiles before).bus
      (fullImageGcCallerMovReturned profiles before).inputs.hold = none := by
  simpa [BusControl.grantDecision,fullImageGcCallerMovReturned,InputControl.afterInstruction,
    fullImageGcCallerMovRetired,ExecutionPhases.retire,fullImageGcCallerMovDecoded,Retirement.finishData,
    Retirement.needsQueueReset,fullImageGcCallerMovData,ExecutionPhases.begin,ExecutionData.beginInstruction,
    fullImageGcPairConsumed,Prefetch.consume,unlocked] using noGrant

theorem fullImageGcCallerXchgReturned_decision (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false)
    (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageGcCallerXchgReturned profiles before).bus.machine.arch.flags
      (fullImageGcCallerXchgReturned profiles before).bus.machine.pending
      (fullImageGcCallerXchgReturned profiles before).bus.machine.recognition
      (fullImageGcCallerXchgReturned profiles before).inputs.intr = .executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImageGcCallerXchgReturned,InputControl.afterInstruction,fullImageGcCallerXchgRetired,
      ExecutionPhases.retire,fullImageGcCallerXchgData,ExecutionPhases.begin,ExecutionData.beginInstruction,
      fullImageGcCallerXchgConsumed,Prefetch.consume,fullImageGcCallerXchgDecoded,fullImageGcCallerXchgArch,
      Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,
      Retirement.trapAt,SectorLisp.X86.execute,SectorLisp.X86.readOperand,SectorLisp.X86.writeOperand,SectorLisp.X86.setReg,SectorLisp.X86.setIp,
      InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

theorem fullImageGcCallerXchgReturned_noGrant (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageGcCallerXchgReturned profiles before).bus
      (fullImageGcCallerXchgReturned profiles before).inputs.hold = none := by
  simpa [BusControl.grantDecision,fullImageGcCallerXchgReturned,InputControl.afterInstruction,
    fullImageGcCallerXchgRetired,ExecutionPhases.retire,fullImageGcCallerXchgDecoded,Retirement.finishData,
    Retirement.needsQueueReset,fullImageGcCallerXchgData,ExecutionPhases.begin,ExecutionData.beginInstruction,
    fullImageGcCallerXchgConsumed,Prefetch.consume,unlocked] using noGrant

def fullImageGcCallerPrelude3Returned (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  fullImageGcCallerXchgReturned profiles
    (fullImageGcCallerMovReturned profiles (fullImageGcCallerPopReturned profiles before))

/-- All three pre-CALL actions share one execution, derive the actual root,
mark and SI, and leave an empty queue at raw452 with provenance from RAM. -/
theorem fullCompile_gc_caller_prelude3_event_execution {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = 448)
    (fresh : before.bus.machine.prefetch.bytes = []) (next : before.bus.machine.prefetch.nextOffset = 448)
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
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    ∃ events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before)
        events (.ordinary (fullImageGcCallerPrelude3Returned profiles before)) ∧
      SectorLisp.X86.ArchitectureCore.Steps 3 before.bus.machine.arch
        (fullImageGcCallerPrelude3Returned profiles before).bus.machine.arch ∧
      (fullImageGcCallerPrelude3Returned profiles before).bus.machine.arch = SectorLisp.X86.gcCall3 before.bus.machine.arch ∧
      (fullImageGcCallerPrelude3Returned profiles before).bus.machine.prefetch.bytes = [] ∧
      (fullImageGcCallerPrelude3Returned profiles before).bus.machine.prefetch.nextOffset = 452 ∧
      (fullImageGcCallerPrelude3Returned profiles before).bus.machine.arch.ip = 452 ∧
      (fullImageGcCallerPrelude3Returned profiles before).inputs = before.inputs ∧
      (fullImageGcCallerPrelude3Returned profiles before).world = before.world ∧
      RuntimePatchesLoaded image (fullImageGcCallerPrelude3Returned profiles before).bus.machine.arch ∧
      BusControl.grantDecision (fullImageGcCallerPrelude3Returned profiles before).bus
        (fullImageGcCallerPrelude3Returned profiles before).inputs.hold = none ∧
      InterruptControl.chooseBoundary (fullImageGcCallerPrelude3Returned profiles before).bus.machine.arch.flags
        (fullImageGcCallerPrelude3Returned profiles before).bus.machine.pending
        (fullImageGcCallerPrelude3Returned profiles before).bus.machine.recognition
        (fullImageGcCallerPrelude3Returned profiles before).inputs.intr = .executeNext := by
  let first := fullImageGcCallerPopReturned profiles before
  let second := fullImageGcCallerMovReturned profiles first
  let final := fullImageGcCallerXchgReturned profiles second
  have firstRuntime : RuntimePatchesLoaded image first.bus.machine.arch := runtime
  have secondRuntime : RuntimePatchesLoaded image second.bus.machine.arch := runtime
  have firstDecision := fullImageGcCallerPopReturned_decision profiles before noNmi noIntr noTrap
  have secondDecision := fullImageGcCallerMovReturned_decision profiles first noNmi noIntr noTrap
  have finalDecision := fullImageGcCallerXchgReturned_decision profiles second noNmi noIntr noTrap
  have firstGrant := fullImageGcCallerPopReturned_noGrant profiles before unlocked noGrant
  have secondGrant := fullImageGcCallerMovReturned_noGrant profiles first rfl firstGrant
  have finalGrant := fullImageGcCallerXchgReturned_noGrant profiles second rfl secondGrant
  have firstEntry : first.bus.machine.arch.ip = 449 := by
    change before.bus.machine.arch.ip+1 = 449
    rw [entry]; rfl
  have secondEntry : second.bus.machine.arch.ip = 451 := by
    change first.bus.machine.arch.ip+2 = 451
    rw [firstEntry]; rfl
  have finalEntry : final.bus.machine.arch.ip = 452 := by
    change second.bus.machine.arch.ip+1 = 452
    rw [secondEntry]; rfl
  have step1 := fullCompile_gc_caller_pop_event_step profiles haltProfile waitProfile compiled runtime cs
    fresh next owner platform coherent running noReset previousReset boundary idle noAcknowledge decision noGrant
  have step2 := fullCompile_gc_caller_mov_event_step (before := first) profiles haltProfile waitProfile
    compiled firstRuntime cs rfl rfl owner platform rfl rfl noReset previousReset boundary idle noAcknowledge firstDecision
  have step3 := fullImageGc_caller_xchg_event_step (before := second) profiles haltProfile waitProfile
    rfl platform rfl rfl noReset previousReset boundary idle noAcknowledge secondDecision
  have core1 := fullCompile_gc_caller_pop_returned_core profiles before compiled runtime cs entry
  have core2 := fullCompile_gc_caller_mov_returned_core profiles first compiled firstRuntime cs firstEntry
  have core3 := fullCompile_gc_caller_xchg_returned_core profiles second compiled secondRuntime cs secondEntry
  exact ⟨_,RunControl.Steps.next step1 (RunControl.Steps.next step2 (RunControl.Steps.next step3 (.refl _))),
    .succ core1 (.succ core2 (.succ core3 (.zero _))),rfl,rfl,rfl,finalEntry,rfl,
    coherent.symm,runtime,finalGrant,finalDecision⟩

end SlispCompiler.Correctness
