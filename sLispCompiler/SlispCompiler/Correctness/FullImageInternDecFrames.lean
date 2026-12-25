/- Actual native DEC DI; aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageInternDecCore
import SlispCompiler.Correctness.FullImageReadonlyRegisterFrame

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_intern_dec_returned_frame (profiles : ExecutionData.Profiles)
    (queued : Bool) (before : InputControl.State Memory) :
    (fullImageInternDecReturned queued profiles before).bus.machine.arch = fullImageInternDecArch before.bus.machine.arch ∧
    (fullImageInternDecReturned queued profiles before).bus.machine.prefetch = (fullImageInternDecConsumed queued before.bus.machine).prefetch ∧
    (fullImageInternDecReturned queued profiles before).bus.machine.arch.regs = (SectorLisp.X86.setReg before.bus.machine.arch .di (Arithmetic.unaryResult .word .dec (before.bus.machine.arch.regs .di))).regs ∧
    (fullImageInternDecReturned queued profiles before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImageInternDecReturned queued profiles before).bus.machine.arch.memory = before.bus.machine.arch.memory ∧
    (fullImageInternDecReturned queued profiles before).bus.machine.arch.ip = before.bus.machine.arch.ip+1 ∧
    (fullImageInternDecReturned queued profiles before).world = before.bus.machine.arch.memory ∧
    (fullImageInternDecReturned queued profiles before).inputs = before.inputs := by
  cases queued
  all_goals simp only [fullImageInternDecReturned,fullImageInternDecRetired,fullImageInternDecData,fullImageInternDecConsumed,ite_true,Bool.false_eq_true,ite_false] <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_intern_dec_returned_control (profiles : ExecutionData.Profiles)
    (queued : Bool) (before : InputControl.State Memory) :
    (fullImageInternDecReturned queued profiles before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageInternDecReturned queued profiles before).bus.machine.mode = .running ∧
    (fullImageInternDecReturned queued profiles before).previousReset = before.previousReset ∧
    (fullImageInternDecReturned queued profiles before).phase = before.phase ∧
    (fullImageInternDecReturned queued profiles before).bus.cycleActive = before.bus.cycleActive ∧
    (fullImageInternDecReturned queued profiles before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageInternDecReturned queued profiles before).bus.machine.locked = false ∧
    (fullImageInternDecReturned queued profiles before).bus.machine.pending.nmi = before.bus.machine.pending.nmi ∧
    (fullImageInternDecReturned queued profiles before).bus.machine.arch.flags.trap = before.bus.machine.arch.flags.trap := by
  cases queued
  all_goals simp only [fullImageInternDecReturned,fullImageInternDecRetired,fullImageInternDecData,fullImageInternDecConsumed,ite_true,Bool.false_eq_true,ite_false] <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_intern_dec_returned_decision (profiles : ExecutionData.Profiles)
    (queued : Bool) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageInternDecReturned queued profiles before).bus.machine.arch.flags
      (fullImageInternDecReturned queued profiles before).bus.machine.pending
      (fullImageInternDecReturned queued profiles before).bus.machine.recognition
      (fullImageInternDecReturned queued profiles before).inputs.intr = .executeNext := by
  cases queued
  all_goals simp only [fullImageInternDecReturned,fullImageInternDecRetired,fullImageInternDecData,fullImageInternDecConsumed,ite_true,Bool.false_eq_true,ite_false]
  all_goals
    cases sampling : profiles.trapSampling <;>
      simp [InputControl.afterInstruction,ExecutionPhases.retire,ExecutionPhases.begin,
        Prefetch.consume,fullImageRetFreshConsumed,fullImageInternDecDecoded,
        Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.trapAt,
        Retirement.windowFor,ExecutionData.beginInstruction,fullImageInternDecArch,fullImageInternDecDataArch,SectorLisp.X86.setReg,ExecutionData.advance,
        ArithmeticBus.flagged,OperandBus.refresh,Arithmetic.unaryFlags,Arithmetic.carryFlags,
        InterruptControl.chooseBoundary,SectorLisp.X86.setIp,sampling,noNmi,noIntr,noTrap]

theorem fullImage_intern_dec_returned_noGrant (profiles : ExecutionData.Profiles)
    (queued : Bool) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageInternDecReturned queued profiles before).bus
      (fullImageInternDecReturned queued profiles before).inputs.hold = none := by
  cases queued
  all_goals simp only [fullImageInternDecReturned,fullImageInternDecRetired,fullImageInternDecData,fullImageInternDecConsumed,ite_true,Bool.false_eq_true,ite_false] <;>
    simpa [BusControl.grantDecision,InputControl.afterInstruction,ExecutionPhases.retire,fullImageInternDecDecoded,
      Retirement.finishData,Retirement.needsQueueReset,ExecutionPhases.begin,ExecutionData.beginInstruction,
      Prefetch.consume,fullImageRetFreshConsumed,unlocked] using noGrant

theorem fullImage_intern_dec_returned_ready (queued : Bool) (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) (pre : FullImageNativeEventReady before before) :
    FullImageNativeEventReady before (fullImageInternDecReturned queued profiles before) := by
  obtain ⟨arch,prefetch,regs,segments,memory,ip,world,inputs⟩ := fullImage_intern_dec_returned_frame profiles queued before
  obtain ⟨owner,running,reset,phase,idle,ack,unlocked,nmi,trap⟩ := fullImage_intern_dec_returned_control profiles queued before
  exact ⟨world.trans memory.symm,inputs,owner.trans pre.owner,running,by rw [inputs];exact pre.noReset,reset.trans pre.previousReset,
    phase.trans pre.boundary,idle.trans pre.idle,ack.trans pre.acknowledge,unlocked,nmi.trans pre.noNmi,by rw [inputs];exact pre.noIntr,
    trap.trans pre.noTrap,fullImage_intern_dec_returned_noGrant profiles queued before pre.unlocked pre.noGrant,
    fullImage_intern_dec_returned_decision profiles queued before pre.noNmi pre.noIntr pre.noTrap⟩

end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_intern_dec_returned_frame
#print axioms SlispCompiler.Correctness.fullImage_intern_dec_returned_control
#print axioms SlispCompiler.Correctness.fullImage_intern_dec_returned_decision
#print axioms SlispCompiler.Correctness.fullImage_intern_dec_returned_noGrant
#print axioms SlispCompiler.Correctness.fullImage_intern_dec_returned_ready
