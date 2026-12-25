import SlispCompiler.Correctness.FullImageInternAppendAddCore
import SlispCompiler.Correctness.FullImageReadonlyRegisterFrame

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_intern_append_add_returned_frame (profiles : ExecutionData.Profiles)
    (queued : Bool) (site : Nat) (auxiliary : Bool) (before : InputControl.State Memory) :
    (fullImageInternAppendAddReturned queued profiles site auxiliary before).bus.machine.arch = fullImageInternAppendAddArch auxiliary before.bus.machine.arch ∧
    (fullImageInternAppendAddReturned queued profiles site auxiliary before).bus.machine.prefetch = (fullImageInternAppendAddConsumed queued before.bus.machine site).prefetch ∧
    (fullImageInternAppendAddReturned queued profiles site auxiliary before).bus.machine.arch.regs = (SectorLisp.X86.setReg before.bus.machine.arch .ax (before.bus.machine.arch.regs .ax + before.bus.machine.arch.regs .cx)).regs ∧
    (fullImageInternAppendAddReturned queued profiles site auxiliary before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImageInternAppendAddReturned queued profiles site auxiliary before).bus.machine.arch.memory = before.bus.machine.arch.memory ∧
    (fullImageInternAppendAddReturned queued profiles site auxiliary before).bus.machine.arch.ip = before.bus.machine.arch.ip+2 ∧
    (fullImageInternAppendAddReturned queued profiles site auxiliary before).world = before.bus.machine.arch.memory ∧
    (fullImageInternAppendAddReturned queued profiles site auxiliary before).inputs = before.inputs := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageInternAppendAddReturned,fullImageInternAppendAddRetired,fullImageInternAppendAddData,fullImageInternAppendAddConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_intern_append_add_returned_control (profiles : ExecutionData.Profiles)
    (queued : Bool) (site : Nat) (auxiliary : Bool) (before : InputControl.State Memory) :
    (fullImageInternAppendAddReturned queued profiles site auxiliary before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageInternAppendAddReturned queued profiles site auxiliary before).bus.machine.mode = .running ∧
    (fullImageInternAppendAddReturned queued profiles site auxiliary before).previousReset = before.previousReset ∧
    (fullImageInternAppendAddReturned queued profiles site auxiliary before).phase = before.phase ∧
    (fullImageInternAppendAddReturned queued profiles site auxiliary before).bus.cycleActive = before.bus.cycleActive ∧
    (fullImageInternAppendAddReturned queued profiles site auxiliary before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageInternAppendAddReturned queued profiles site auxiliary before).bus.machine.locked = false ∧
    (fullImageInternAppendAddReturned queued profiles site auxiliary before).bus.machine.pending.nmi = before.bus.machine.pending.nmi ∧
    (fullImageInternAppendAddReturned queued profiles site auxiliary before).bus.machine.arch.flags.trap = before.bus.machine.arch.flags.trap := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageInternAppendAddReturned,fullImageInternAppendAddRetired,fullImageInternAppendAddData,fullImageInternAppendAddConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_intern_append_add_returned_decision (profiles : ExecutionData.Profiles)
    (queued : Bool) (site : Nat) (auxiliary : Bool) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageInternAppendAddReturned queued profiles site auxiliary before).bus.machine.arch.flags
      (fullImageInternAppendAddReturned queued profiles site auxiliary before).bus.machine.pending
      (fullImageInternAppendAddReturned queued profiles site auxiliary before).bus.machine.recognition
      (fullImageInternAppendAddReturned queued profiles site auxiliary before).inputs.intr = .executeNext := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageInternAppendAddReturned,fullImageInternAppendAddRetired,fullImageInternAppendAddData,fullImageInternAppendAddConsumed,even,ite_true,Bool.false_eq_true,ite_false]
  all_goals
    cases sampling : profiles.trapSampling <;>
      simp [InputControl.afterInstruction,ExecutionPhases.retire,ExecutionPhases.begin,
        fullImageFreshTwoConsumed,fullImageFreshOddPairConsumed,fullImageGcPairConsumed,fullImageInternAppendAddDecoded,
        Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.trapAt,
        Retirement.windowFor,ExecutionData.beginInstruction,fullImageInternAppendAddArch,fullImageInternAppendAddDataArch,SectorLisp.X86.setReg,ExecutionData.advance,
        ArithmeticBus.flagged,OperandBus.refresh,Arithmetic.aluFlags,Arithmetic.carryFlags,
        InterruptControl.chooseBoundary,SectorLisp.X86.setIp,sampling,noNmi,noIntr,noTrap]

theorem fullImage_intern_append_add_returned_noGrant (profiles : ExecutionData.Profiles)
    (queued : Bool) (site : Nat) (auxiliary : Bool) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageInternAppendAddReturned queued profiles site auxiliary before).bus
      (fullImageInternAppendAddReturned queued profiles site auxiliary before).inputs.hold = none := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageInternAppendAddReturned,fullImageInternAppendAddRetired,fullImageInternAppendAddData,fullImageInternAppendAddConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;>
    simpa [BusControl.grantDecision,InputControl.afterInstruction,ExecutionPhases.retire,fullImageInternAppendAddDecoded,
      Retirement.finishData,Retirement.needsQueueReset,ExecutionPhases.begin,ExecutionData.beginInstruction,
      fullImageFreshTwoConsumed,fullImageFreshOddPairConsumed,fullImageGcPairConsumed,unlocked] using noGrant

theorem fullImage_intern_append_add_returned_ready (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat) (auxiliary : Bool)
    (before : InputControl.State Memory) (pre : FullImageNativeEventReady before before) :
    FullImageNativeEventReady before (fullImageInternAppendAddReturned queued profiles site auxiliary before) := by
  obtain ⟨arch,prefetch,regs,segments,memory,ip,world,inputs⟩ := fullImage_intern_append_add_returned_frame profiles queued site auxiliary before
  obtain ⟨owner,running,reset,phase,idle,ack,unlocked,nmi,trap⟩ := fullImage_intern_append_add_returned_control profiles queued site auxiliary before
  exact ⟨world.trans memory.symm,inputs,owner.trans pre.owner,running,by rw [inputs];exact pre.noReset,reset.trans pre.previousReset,
    phase.trans pre.boundary,idle.trans pre.idle,ack.trans pre.acknowledge,unlocked,nmi.trans pre.noNmi,by rw [inputs];exact pre.noIntr,
    trap.trans pre.noTrap,fullImage_intern_append_add_returned_noGrant profiles queued site auxiliary before pre.unlocked pre.noGrant,
    fullImage_intern_append_add_returned_decision profiles queued site auxiliary before pre.noNmi pre.noIntr pre.noTrap⟩


end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullImage_intern_append_add_returned_frame
#print axioms SlispCompiler.Correctness.fullImage_intern_append_add_returned_ready
