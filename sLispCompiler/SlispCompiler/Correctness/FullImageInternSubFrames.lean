/- Actual native SUB BP,CX; aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageInternSubCore
import SlispCompiler.Correctness.FullImageReadonlyRegisterFrame

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_intern_sub_returned_frame (profiles : ExecutionData.Profiles)
    (queued : Bool) (site : Nat) (before : InputControl.State Memory) :
    (fullImageInternSubReturned queued profiles site before).bus.machine.arch = fullImageInternSubArch before.bus.machine.arch ∧
    (fullImageInternSubReturned queued profiles site before).bus.machine.prefetch = (fullImageInternSubConsumed queued before.bus.machine site).prefetch ∧
    (fullImageInternSubReturned queued profiles site before).bus.machine.arch.regs = (SectorLisp.X86.setReg before.bus.machine.arch .bp (before.bus.machine.arch.regs .bp - before.bus.machine.arch.regs .cx)).regs ∧
    (fullImageInternSubReturned queued profiles site before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImageInternSubReturned queued profiles site before).bus.machine.arch.memory = before.bus.machine.arch.memory ∧
    (fullImageInternSubReturned queued profiles site before).bus.machine.arch.ip = before.bus.machine.arch.ip+2 ∧
    (fullImageInternSubReturned queued profiles site before).world = before.bus.machine.arch.memory ∧
    (fullImageInternSubReturned queued profiles site before).inputs = before.inputs := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageInternSubReturned,fullImageInternSubRetired,fullImageInternSubData,fullImageInternSubConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_intern_sub_returned_control (profiles : ExecutionData.Profiles)
    (queued : Bool) (site : Nat) (before : InputControl.State Memory) :
    (fullImageInternSubReturned queued profiles site before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageInternSubReturned queued profiles site before).bus.machine.mode = .running ∧
    (fullImageInternSubReturned queued profiles site before).previousReset = before.previousReset ∧
    (fullImageInternSubReturned queued profiles site before).phase = before.phase ∧
    (fullImageInternSubReturned queued profiles site before).bus.cycleActive = before.bus.cycleActive ∧
    (fullImageInternSubReturned queued profiles site before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageInternSubReturned queued profiles site before).bus.machine.locked = false ∧
    (fullImageInternSubReturned queued profiles site before).bus.machine.pending.nmi = before.bus.machine.pending.nmi ∧
    (fullImageInternSubReturned queued profiles site before).bus.machine.arch.flags.trap = before.bus.machine.arch.flags.trap := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageInternSubReturned,fullImageInternSubRetired,fullImageInternSubData,fullImageInternSubConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_intern_sub_returned_decision (profiles : ExecutionData.Profiles)
    (queued : Bool) (site : Nat) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageInternSubReturned queued profiles site before).bus.machine.arch.flags
      (fullImageInternSubReturned queued profiles site before).bus.machine.pending
      (fullImageInternSubReturned queued profiles site before).bus.machine.recognition
      (fullImageInternSubReturned queued profiles site before).inputs.intr = .executeNext := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageInternSubReturned,fullImageInternSubRetired,fullImageInternSubData,fullImageInternSubConsumed,even,ite_true,Bool.false_eq_true,ite_false]
  all_goals
    cases sampling : profiles.trapSampling <;>
      simp [InputControl.afterInstruction,ExecutionPhases.retire,ExecutionPhases.begin,
        fullImageFreshTwoConsumed,fullImageFreshOddPairConsumed,fullImageGcPairConsumed,fullImageInternSubDecoded,
        Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.trapAt,
        Retirement.windowFor,ExecutionData.beginInstruction,fullImageInternSubArch,fullImageInternSubDataArch,SectorLisp.X86.setReg,ExecutionData.advance,
        ArithmeticBus.flagged,OperandBus.refresh,Arithmetic.aluFlags,Arithmetic.carryFlags,
        InterruptControl.chooseBoundary,SectorLisp.X86.setIp,sampling,noNmi,noIntr,noTrap]

theorem fullImage_intern_sub_returned_noGrant (profiles : ExecutionData.Profiles)
    (queued : Bool) (site : Nat) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageInternSubReturned queued profiles site before).bus
      (fullImageInternSubReturned queued profiles site before).inputs.hold = none := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageInternSubReturned,fullImageInternSubRetired,fullImageInternSubData,fullImageInternSubConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;>
    simpa [BusControl.grantDecision,InputControl.afterInstruction,ExecutionPhases.retire,fullImageInternSubDecoded,
      Retirement.finishData,Retirement.needsQueueReset,ExecutionPhases.begin,ExecutionData.beginInstruction,
      fullImageFreshTwoConsumed,fullImageFreshOddPairConsumed,fullImageGcPairConsumed,unlocked] using noGrant

theorem fullImage_intern_sub_returned_ready (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat)
    (before : InputControl.State Memory) (pre : FullImageNativeEventReady before before) :
    FullImageNativeEventReady before (fullImageInternSubReturned queued profiles site before) := by
  obtain ⟨arch,prefetch,regs,segments,memory,ip,world,inputs⟩ := fullImage_intern_sub_returned_frame profiles queued site before
  obtain ⟨owner,running,reset,phase,idle,ack,unlocked,nmi,trap⟩ := fullImage_intern_sub_returned_control profiles queued site before
  exact ⟨world.trans memory.symm,inputs,owner.trans pre.owner,running,by rw [inputs];exact pre.noReset,reset.trans pre.previousReset,
    phase.trans pre.boundary,idle.trans pre.idle,ack.trans pre.acknowledge,unlocked,nmi.trans pre.noNmi,by rw [inputs];exact pre.noIntr,
    trap.trans pre.noTrap,fullImage_intern_sub_returned_noGrant profiles queued site before pre.unlocked pre.noGrant,
    fullImage_intern_sub_returned_decision profiles queued site before pre.noNmi pre.noIntr pre.noTrap⟩

end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_intern_sub_returned_frame
#print axioms SlispCompiler.Correctness.fullImage_intern_sub_returned_control
#print axioms SlispCompiler.Correctness.fullImage_intern_sub_returned_decision
#print axioms SlispCompiler.Correctness.fullImage_intern_sub_returned_noGrant
#print axioms SlispCompiler.Correctness.fullImage_intern_sub_returned_ready
