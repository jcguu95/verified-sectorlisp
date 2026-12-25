import SlispCompiler.Correctness.FullImageGcPrepEventBridge
import SectorLisp.X86.GcMoveSetup

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

theorem fullImageGcPrepReturned_decision (kind : FullImageGcPrepKind)
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageGcPrepReturned kind profiles before).bus.machine.arch.flags
      (fullImageGcPrepReturned kind profiles before).bus.machine.pending
      (fullImageGcPrepReturned kind profiles before).bus.machine.recognition
      (fullImageGcPrepReturned kind profiles before).inputs.intr = .executeNext := by
  cases kind <;> cases sampling : profiles.trapSampling <;>
    simp [fullImageGcPrepReturned,InputControl.afterInstruction,fullImageGcPrepRetired,
      ExecutionPhases.retire,fullImageGcPrepData,ExecutionPhases.begin,ExecutionData.beginInstruction,
      fullImageGcPairConsumed,FullImageGcPrepKind.instruction,fullImageGcPrepArch,
      Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,
      Retirement.trapAt,ExecutionData.advance,ArithmeticBus.flagged,OperandBus.refresh,
      Arithmetic.aluFlags,Arithmetic.carryFlags,SectorLisp.X86.execute,SectorLisp.X86.writeOperand,
      SectorLisp.X86.setReg,SectorLisp.X86.setIp,SectorLisp.X86.writeByteReg,
      InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

theorem fullImageGcPrepReturned_noGrant (kind : FullImageGcPrepKind)
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageGcPrepReturned kind profiles before).bus
      (fullImageGcPrepReturned kind profiles before).inputs.hold = none := by
  cases kind <;>
    simpa [BusControl.grantDecision,fullImageGcPrepReturned,InputControl.afterInstruction,
      fullImageGcPrepRetired,ExecutionPhases.retire,FullImageGcPrepKind.instruction,Retirement.finishData,
      Retirement.needsQueueReset,fullImageGcPrepData,ExecutionPhases.begin,ExecutionData.beginInstruction,
      fullImageGcPairConsumed,unlocked] using noGrant

theorem fullCompile_gc_prep_returned_core {text : String} {image : Image}
    (kind : FullImageGcPrepKind) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = BitVec.ofNat 16 kind.offset) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch
      (fullImageGcPrepReturned kind profiles before).bus.machine.arch := by
  have core : SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch
      (fullImageGcPrepArch kind before.bus.machine.arch) := by
    rw [fullImageGc_prep_arch]
    exact fullImageGcOriginal_core_step
      (fullCompile_gcCall_originalWindow compiled runtime
        (offset := kind.offset) (by cases kind <;> decide) (by cases kind <;> decide))
      cs entry (by decide) (by cases kind <;> decide) (by intro suffix; cases kind <;> rfl)
  cases kind <;> exact core

def fullImageGcPrep3Returned (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :=
  fullImageGcPrepReturned .sub profiles
    (fullImageGcPrepReturned .add profiles (fullImageGcPrepReturned .mov profiles before))

/-- Real MOV→ADD→SUB execution produces CMP's queued opcode and control
resources. No subsequent success history or replacement queue is assumed. -/
theorem fullCompile_gc_prep3_event_execution {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = 455)
    (queued : before.bus.machine.prefetch.bytes = [0x89])
    (next : before.bus.machine.prefetch.nextOffset = 456) (owner : before.bus.machine.busOwner = .cpu)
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
        events (.ordinary (fullImageGcPrep3Returned profiles before)) ∧
      SectorLisp.X86.ArchitectureCore.Steps 3 before.bus.machine.arch
        (fullImageGcPrep3Returned profiles before).bus.machine.arch ∧
      (fullImageGcPrep3Returned profiles before).bus.machine.arch =
        SectorLisp.X86.gcMovePrep3 before.bus.machine.arch ∧
      (fullImageGcPrep3Returned profiles before).bus.machine.prefetch.bytes = [0x3c] ∧
      (fullImageGcPrep3Returned profiles before).bus.machine.prefetch.nextOffset = 462 ∧
      (fullImageGcPrep3Returned profiles before).bus.machine.arch.ip = 461 ∧
      (fullImageGcPrep3Returned profiles before).inputs = before.inputs ∧
      (fullImageGcPrep3Returned profiles before).world = before.world ∧
      RuntimePatchesLoaded image (fullImageGcPrep3Returned profiles before).bus.machine.arch ∧
      BusControl.grantDecision (fullImageGcPrep3Returned profiles before).bus
        (fullImageGcPrep3Returned profiles before).inputs.hold = none ∧
      InterruptControl.chooseBoundary (fullImageGcPrep3Returned profiles before).bus.machine.arch.flags
        (fullImageGcPrep3Returned profiles before).bus.machine.pending
        (fullImageGcPrep3Returned profiles before).bus.machine.recognition
        (fullImageGcPrep3Returned profiles before).inputs.intr = .executeNext := by
  let first := fullImageGcPrepReturned .mov profiles before
  let second := fullImageGcPrepReturned .add profiles first
  let final := fullImageGcPrepReturned .sub profiles second
  have firstRuntime : RuntimePatchesLoaded image first.bus.machine.arch := runtime
  have secondRuntime : RuntimePatchesLoaded image second.bus.machine.arch := runtime
  have firstDecision := fullImageGcPrepReturned_decision .mov profiles before noNmi noIntr noTrap
  have secondDecision := fullImageGcPrepReturned_decision .add profiles first noNmi noIntr noTrap
  have finalDecision := fullImageGcPrepReturned_decision .sub profiles second noNmi noIntr noTrap
  have firstGrant := fullImageGcPrepReturned_noGrant .mov profiles before unlocked noGrant
  have secondGrant := fullImageGcPrepReturned_noGrant .add profiles first rfl firstGrant
  have finalGrant := fullImageGcPrepReturned_noGrant .sub profiles second rfl secondGrant
  have firstEntry : first.bus.machine.arch.ip = 457 := by
    change before.bus.machine.arch.ip + 2 = 457
    rw [entry]
    rfl
  have secondEntry : second.bus.machine.arch.ip = 459 := by
    change first.bus.machine.arch.ip + 2 = 459
    rw [firstEntry]
    rfl
  have finalEntry : final.bus.machine.arch.ip = 461 := by
    change second.bus.machine.arch.ip + 2 = 461
    rw [secondEntry]
    rfl
  have step1 := fullCompile_gc_prep_event_step .mov profiles haltProfile waitProfile compiled runtime cs
    queued next owner platform coherent running noReset previousReset boundary idle noAcknowledge decision
  have step2 := fullCompile_gc_prep_event_step (before := first) .add profiles haltProfile waitProfile
    compiled firstRuntime cs rfl rfl owner platform rfl rfl noReset previousReset boundary idle noAcknowledge firstDecision
  have step3 := fullCompile_gc_prep_event_step (before := second) .sub profiles haltProfile waitProfile
    compiled secondRuntime cs rfl rfl owner platform rfl rfl noReset previousReset boundary idle noAcknowledge secondDecision
  have core1 := fullCompile_gc_prep_returned_core .mov profiles before compiled runtime cs entry
  have core2 := fullCompile_gc_prep_returned_core .add profiles first compiled firstRuntime cs firstEntry
  have core3 := fullCompile_gc_prep_returned_core .sub profiles second compiled secondRuntime cs secondEntry
  have finalArch : final.bus.machine.arch = SectorLisp.X86.gcMovePrep3 before.bus.machine.arch := by
    change fullImageGcPrepArch .sub (fullImageGcPrepArch .add (fullImageGcPrepArch .mov before.bus.machine.arch)) = _
    rw [fullImageGc_prep_arch,fullImageGc_prep_arch,fullImageGc_prep_arch]
    rfl
  exact ⟨_,RunControl.Steps.next step1 (RunControl.Steps.next step2 (RunControl.Steps.next step3 (.refl _))),
    .succ core1 (.succ core2 (.succ core3 (.zero _))),finalArch,rfl,rfl,finalEntry,rfl,
    coherent.symm,runtime,finalGrant,finalDecision⟩

end SlispCompiler.Correctness
