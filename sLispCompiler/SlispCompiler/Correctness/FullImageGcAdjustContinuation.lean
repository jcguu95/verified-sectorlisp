import SlispCompiler.Correctness.FullImageGcAdjustEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

theorem fullImage_gc_adjust_returned_arch (isAdd : Bool) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImageGcAdjustReturned isAdd profiles before).bus.machine.arch = fullImageGcAdjustArch isAdd before.bus.machine.arch := rfl

theorem fullImage_gc_adjust_returned_frame (isAdd : Bool) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (∀ r, r ≠ .ax → (fullImageGcAdjustReturned isAdd profiles before).bus.machine.arch.regs r = before.bus.machine.arch.regs r) ∧
    (fullImageGcAdjustReturned isAdd profiles before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImageGcAdjustReturned isAdd profiles before).bus.machine.arch.memory = before.bus.machine.arch.memory ∧
    (fullImageGcAdjustReturned isAdd profiles before).bus.machine.arch.ip = before.bus.machine.arch.ip+2 ∧
    (fullImageGcAdjustReturned isAdd profiles before).bus.machine.prefetch.bytes = [] ∧
    (fullImageGcAdjustReturned isAdd profiles before).bus.machine.prefetch.nextOffset = fullImageGcAdjustSite isAdd+2 ∧
    (fullImageGcAdjustReturned isAdd profiles before).world = before.bus.machine.arch.memory ∧
    (fullImageGcAdjustReturned isAdd profiles before).inputs = before.inputs ∧
    (fullImageGcAdjustReturned isAdd profiles before).bus.machine.arch.flags.direction = before.bus.machine.arch.flags.direction ∧
    (fullImageGcAdjustReturned isAdd profiles before).bus.machine.arch.flags.trap = before.bus.machine.arch.flags.trap := by
  refine ⟨?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · intro r notAx
    simp [fullImageGcAdjustReturned,InputControl.afterInstruction,fullImageGcAdjustRetired,ExecutionPhases.retire,Retirement.finishData,Retirement.needsQueueReset,fullImageGcAdjustDecoded,ArithmeticBus.flagged,OperandBus.refresh,OperandBus.ramPlatform,
      fullImageGcAdjustArch,fullImageGcAdjustWrittenArch,ExecutionData.advance,SectorLisp.X86.setIp,SectorLisp.X86.setReg,notAx]
  · exact (Arithmetic.aluFlags_control .word _ _ _ _ false).1
  · exact (Arithmetic.aluFlags_control .word _ _ _ _ false).2.2

structure FullImageGcAdjustQuiet (before final : InputControl.State Memory) : Prop where
  regs : ∀ r, r ≠ .ax → final.bus.machine.arch.regs r = before.bus.machine.arch.regs r
  segments : final.bus.machine.arch.segments = before.bus.machine.arch.segments
  memory : final.bus.machine.arch.memory = before.bus.machine.arch.memory
  direction : final.bus.machine.arch.flags.direction = before.bus.machine.arch.flags.direction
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

theorem fullImage_gc_adjust_returned_control (isAdd : Bool) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImageGcAdjustReturned isAdd profiles before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageGcAdjustReturned isAdd profiles before).bus.machine.mode = .running ∧
    (fullImageGcAdjustReturned isAdd profiles before).previousReset = before.previousReset ∧
    (fullImageGcAdjustReturned isAdd profiles before).phase = before.phase ∧
    (fullImageGcAdjustReturned isAdd profiles before).bus.cycleActive = before.bus.cycleActive ∧
    (fullImageGcAdjustReturned isAdd profiles before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageGcAdjustReturned isAdd profiles before).bus.machine.locked = false ∧
    (fullImageGcAdjustReturned isAdd profiles before).bus.machine.pending.nmi = before.bus.machine.pending.nmi := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_gc_adjust_returned_decision (isAdd : Bool) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false) (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageGcAdjustReturned isAdd profiles before).bus.machine.arch.flags
      (fullImageGcAdjustReturned isAdd profiles before).bus.machine.pending (fullImageGcAdjustReturned isAdd profiles before).bus.machine.recognition
      (fullImageGcAdjustReturned isAdd profiles before).inputs.intr = .executeNext := by
  cases isAdd <;> cases sampling : profiles.trapSampling <;>
    simp [fullImageGcAdjustReturned,InputControl.afterInstruction,fullImageGcAdjustRetired,ExecutionPhases.retire,fullImageGcAdjustData,
      ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageFreshTwoConsumed,fullImageGcAdjustDecoded,
      Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,Retirement.trapAt,
      fullImageGcAdjustArch,ExecutionData.advance,ControlFlow.nextIP,fullImageGcAdjustWrittenArch,fullImageGcAdjustOperation,fullImageGcAdjustReg,ArithmeticBus.flagged,OperandBus.refresh,OperandBus.ramPlatform,Arithmetic.aluFlags,Arithmetic.carryFlags,SectorLisp.X86.RuntimeCore.execute,SectorLisp.X86.LogicCore.execute,SectorLisp.X86.FullCore.execute,SectorLisp.X86.execute,SectorLisp.X86.setIp,SectorLisp.X86.setReg,
      InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

theorem fullImage_gc_adjust_returned_noGrant (isAdd : Bool) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false) (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageGcAdjustReturned isAdd profiles before).bus (fullImageGcAdjustReturned isAdd profiles before).inputs.hold = none := by
  simpa [BusControl.grantDecision,fullImageGcAdjustReturned,InputControl.afterInstruction,fullImageGcAdjustRetired,
    ExecutionPhases.retire,fullImageGcAdjustData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageFreshTwoConsumed,
    fullImageGcAdjustDecoded,Retirement.finishData,Retirement.needsQueueReset,unlocked] using noGrant

theorem fullImage_gc_adjust_returned_quiet (isAdd : Bool) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (owner : before.bus.machine.busOwner = .cpu) (noReset : before.inputs.reset = false) (previousReset : before.previousReset = false)
    (boundary : before.phase = .boundary) (idle : before.bus.cycleActive = false) (ack : before.bus.acknowledge = none)
    (unlocked : before.bus.machine.locked = false) (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false) (noTrap : before.bus.machine.arch.flags.trap = false) :
    FullImageGcAdjustQuiet before (fullImageGcAdjustReturned isAdd profiles before) := by
  obtain ⟨regs,segments,memory,_,_,_,world,inputs,direction,trap⟩ := fullImage_gc_adjust_returned_frame isAdd profiles before
  obtain ⟨own,run,reset,phase,cycle,ackEq,lock,nmi⟩ := fullImage_gc_adjust_returned_control isAdd profiles before
  exact {
    regs := regs,segments := segments,memory := memory,direction := direction
    world := world.trans memory.symm,inputs := inputs,owner := own.trans owner,running := run
    noReset := (congrArg Inputs.reset inputs).trans noReset,reset := reset.trans previousReset,phase := phase.trans boundary
    idle := cycle.trans idle,ack := ackEq.trans ack,unlocked := lock,nmi := nmi.trans noNmi
    intr := (congrArg Inputs.intr inputs).trans noIntr,trap := trap.trans noTrap
    grant := fullImage_gc_adjust_returned_noGrant isAdd profiles before unlocked noGrant
    decision := fullImage_gc_adjust_returned_decision isAdd profiles before noNmi noIntr noTrap }

end SlispCompiler.Correctness
