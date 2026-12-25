import SlispCompiler.Correctness.FullImageConsLeaEvents
import SlispCompiler.Correctness.FullImageConsAllocationQuiet

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

theorem fullImage_cons_lea_returned_arch (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImageConsLeaReturned profiles before).bus.machine.arch = consTail246After before.bus.machine.arch := rfl

theorem fullImage_cons_lea_returned_frame (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImageConsLeaReturned profiles before).bus.machine.arch.regs .cx = before.bus.machine.arch.regs .di+4 ∧
    (∀ r, r ≠ .cx → (fullImageConsLeaReturned profiles before).bus.machine.arch.regs r = before.bus.machine.arch.regs r) ∧
    (fullImageConsLeaReturned profiles before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImageConsLeaReturned profiles before).bus.machine.arch.memory = before.bus.machine.arch.memory ∧
    (fullImageConsLeaReturned profiles before).bus.machine.arch.flags = before.bus.machine.arch.flags ∧
    (fullImageConsLeaReturned profiles before).bus.machine.arch.ip = before.bus.machine.arch.ip+3 ∧
    (fullImageConsLeaReturned profiles before).bus.machine.prefetch.bytes = [0x97] ∧
    (fullImageConsLeaReturned profiles before).bus.machine.prefetch.nextOffset = 250 ∧
    (fullImageConsLeaReturned profiles before).world = before.bus.machine.arch.memory ∧
    (fullImageConsLeaReturned profiles before).inputs = before.inputs := by
  refine ⟨(consTail246After_frame _).2.1,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  intro r other;exact consTail246After_reg_frame _ r other

theorem fullImage_cons_lea_returned_control (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImageConsLeaReturned profiles before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageConsLeaReturned profiles before).bus.machine.mode = .running ∧
    (fullImageConsLeaReturned profiles before).previousReset = before.previousReset ∧
    (fullImageConsLeaReturned profiles before).phase = before.phase ∧
    (fullImageConsLeaReturned profiles before).bus.cycleActive = before.bus.cycleActive ∧
    (fullImageConsLeaReturned profiles before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageConsLeaReturned profiles before).bus.machine.locked = false ∧
    (fullImageConsLeaReturned profiles before).bus.machine.pending.nmi = before.bus.machine.pending.nmi := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_cons_lea_returned_decision (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false) (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageConsLeaReturned profiles before).bus.machine.arch.flags
      (fullImageConsLeaReturned profiles before).bus.machine.pending (fullImageConsLeaReturned profiles before).bus.machine.recognition
      (fullImageConsLeaReturned profiles before).inputs.intr = .executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImageConsLeaReturned,InputControl.afterInstruction,fullImageConsLeaRetired,ExecutionPhases.retire,fullImageConsLeaData,
      ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageConsLeaConsumed,fullImageConsLeaDecoded,
      Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,Retirement.trapAt,
      fullImageConsLeaArch,consTail246After,consTail246Instruction,SectorLisp.X86.RuntimeCore.execute,SectorLisp.X86.LogicCore.execute,SectorLisp.X86.FullCore.execute,SectorLisp.X86.execute,SectorLisp.X86.setIp,SectorLisp.X86.setReg,
      InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

theorem fullImage_cons_lea_returned_noGrant (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false) (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageConsLeaReturned profiles before).bus (fullImageConsLeaReturned profiles before).inputs.hold = none := by
  simpa [BusControl.grantDecision,fullImageConsLeaReturned,InputControl.afterInstruction,fullImageConsLeaRetired,
    ExecutionPhases.retire,fullImageConsLeaData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageConsLeaConsumed,
    fullImageConsLeaDecoded,Retirement.finishData,Retirement.needsQueueReset,unlocked] using noGrant

theorem fullImage_cons_lea_returned_quiet (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (owner : before.bus.machine.busOwner = .cpu) (noReset : before.inputs.reset = false) (previousReset : before.previousReset = false)
    (boundary : before.phase = .boundary) (idle : before.bus.cycleActive = false) (ack : before.bus.acknowledge = none)
    (unlocked : before.bus.machine.locked = false) (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false) (noTrap : before.bus.machine.arch.flags.trap = false) :
    FullImageConsAllocationQuiet before (fullImageConsLeaReturned profiles before) := by
  obtain ⟨_,regs,segments,memory,flags,_,_,_,world,inputs⟩ := fullImage_cons_lea_returned_frame profiles before
  obtain ⟨own,run,reset,phase,cycle,ackEq,lock,nmi⟩ := fullImage_cons_lea_returned_control profiles before
  exact {
    segments := segments,flags := flags,ax := regs .ax (by decide),bx := regs .bx (by decide),sp := regs .sp (by decide)
    world := world.trans memory.symm,inputs := inputs,owner := own.trans owner,running := run
    noReset := (congrArg Inputs.reset inputs).trans noReset,reset := reset.trans previousReset,phase := phase.trans boundary
    idle := cycle.trans idle,ack := ackEq.trans ack,unlocked := lock,nmi := nmi.trans noNmi
    intr := (congrArg Inputs.intr inputs).trans noIntr,trap := (congrArg SectorLisp.X86.Flags.trap flags).trans noTrap
    grant := fullImage_cons_lea_returned_noGrant profiles before unlocked noGrant
    decision := fullImage_cons_lea_returned_decision profiles before noNmi noIntr noTrap }

end SlispCompiler.Correctness
