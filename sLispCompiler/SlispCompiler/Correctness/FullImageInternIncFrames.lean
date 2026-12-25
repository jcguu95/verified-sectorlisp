/- Actual native INC BP; aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageInternIncCore
import SlispCompiler.Correctness.FullImageReadonlyRegisterFrame

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_intern_inc_returned_frame (profiles : ExecutionData.Profiles)
    (queued : Bool) (before : InputControl.State Memory) :
    (fullImageInternIncReturned queued profiles before).bus.machine.arch = fullImageInternIncArch before.bus.machine.arch ∧
    (fullImageInternIncReturned queued profiles before).bus.machine.prefetch = (fullImageInternIncConsumed queued before.bus.machine).prefetch ∧
    (fullImageInternIncReturned queued profiles before).bus.machine.arch.regs = (SectorLisp.X86.setReg before.bus.machine.arch .bp (Arithmetic.unaryResult .word .inc (before.bus.machine.arch.regs .bp))).regs ∧
    (fullImageInternIncReturned queued profiles before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImageInternIncReturned queued profiles before).bus.machine.arch.memory = before.bus.machine.arch.memory ∧
    (fullImageInternIncReturned queued profiles before).bus.machine.arch.ip = before.bus.machine.arch.ip+1 ∧
    (fullImageInternIncReturned queued profiles before).world = before.bus.machine.arch.memory ∧
    (fullImageInternIncReturned queued profiles before).inputs = before.inputs := by
  cases queued
  all_goals simp only [fullImageInternIncReturned,fullImageInternIncRetired,fullImageInternIncData,fullImageInternIncConsumed,ite_true,Bool.false_eq_true,ite_false] <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_intern_inc_returned_control (profiles : ExecutionData.Profiles)
    (queued : Bool) (before : InputControl.State Memory) :
    (fullImageInternIncReturned queued profiles before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageInternIncReturned queued profiles before).bus.machine.mode = .running ∧
    (fullImageInternIncReturned queued profiles before).previousReset = before.previousReset ∧
    (fullImageInternIncReturned queued profiles before).phase = before.phase ∧
    (fullImageInternIncReturned queued profiles before).bus.cycleActive = before.bus.cycleActive ∧
    (fullImageInternIncReturned queued profiles before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageInternIncReturned queued profiles before).bus.machine.locked = false ∧
    (fullImageInternIncReturned queued profiles before).bus.machine.pending.nmi = before.bus.machine.pending.nmi ∧
    (fullImageInternIncReturned queued profiles before).bus.machine.arch.flags.trap = before.bus.machine.arch.flags.trap := by
  cases queued
  all_goals simp only [fullImageInternIncReturned,fullImageInternIncRetired,fullImageInternIncData,fullImageInternIncConsumed,ite_true,Bool.false_eq_true,ite_false] <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_intern_inc_returned_decision (profiles : ExecutionData.Profiles)
    (queued : Bool) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageInternIncReturned queued profiles before).bus.machine.arch.flags
      (fullImageInternIncReturned queued profiles before).bus.machine.pending
      (fullImageInternIncReturned queued profiles before).bus.machine.recognition
      (fullImageInternIncReturned queued profiles before).inputs.intr = .executeNext := by
  cases queued
  all_goals simp only [fullImageInternIncReturned,fullImageInternIncRetired,fullImageInternIncData,fullImageInternIncConsumed,ite_true,Bool.false_eq_true,ite_false]
  all_goals
    cases sampling : profiles.trapSampling <;>
      simp [InputControl.afterInstruction,ExecutionPhases.retire,ExecutionPhases.begin,
        Prefetch.consume,fullImageRetFreshConsumed,fullImageInternIncDecoded,
        Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.trapAt,
        Retirement.windowFor,ExecutionData.beginInstruction,fullImageInternIncArch,fullImageInternIncDataArch,SectorLisp.X86.setReg,ExecutionData.advance,
        ArithmeticBus.flagged,OperandBus.refresh,Arithmetic.unaryFlags,Arithmetic.carryFlags,
        InterruptControl.chooseBoundary,SectorLisp.X86.setIp,sampling,noNmi,noIntr,noTrap]

theorem fullImage_intern_inc_returned_noGrant (profiles : ExecutionData.Profiles)
    (queued : Bool) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageInternIncReturned queued profiles before).bus
      (fullImageInternIncReturned queued profiles before).inputs.hold = none := by
  cases queued
  all_goals simp only [fullImageInternIncReturned,fullImageInternIncRetired,fullImageInternIncData,fullImageInternIncConsumed,ite_true,Bool.false_eq_true,ite_false] <;>
    simpa [BusControl.grantDecision,InputControl.afterInstruction,ExecutionPhases.retire,fullImageInternIncDecoded,
      Retirement.finishData,Retirement.needsQueueReset,ExecutionPhases.begin,ExecutionData.beginInstruction,
      Prefetch.consume,fullImageRetFreshConsumed,unlocked] using noGrant

theorem fullImage_intern_inc_returned_ready (queued : Bool) (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) (pre : FullImageNativeEventReady before before) :
    FullImageNativeEventReady before (fullImageInternIncReturned queued profiles before) := by
  obtain ⟨arch,prefetch,regs,segments,memory,ip,world,inputs⟩ := fullImage_intern_inc_returned_frame profiles queued before
  obtain ⟨owner,running,reset,phase,idle,ack,unlocked,nmi,trap⟩ := fullImage_intern_inc_returned_control profiles queued before
  exact ⟨world.trans memory.symm,inputs,owner.trans pre.owner,running,by rw [inputs];exact pre.noReset,reset.trans pre.previousReset,
    phase.trans pre.boundary,idle.trans pre.idle,ack.trans pre.acknowledge,unlocked,nmi.trans pre.noNmi,by rw [inputs];exact pre.noIntr,
    trap.trans pre.noTrap,fullImage_intern_inc_returned_noGrant profiles queued before pre.unlocked pre.noGrant,
    fullImage_intern_inc_returned_decision profiles queued before pre.noNmi pre.noIntr pre.noTrap⟩

end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_intern_inc_returned_frame
#print axioms SlispCompiler.Correctness.fullImage_intern_inc_returned_control
#print axioms SlispCompiler.Correctness.fullImage_intern_inc_returned_decision
#print axioms SlispCompiler.Correctness.fullImage_intern_inc_returned_noGrant
#print axioms SlispCompiler.Correctness.fullImage_intern_inc_returned_ready
