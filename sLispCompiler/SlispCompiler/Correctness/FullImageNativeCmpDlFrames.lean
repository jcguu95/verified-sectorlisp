import SlispCompiler.Correctness.FullImageNativeCmpDlCore
import SlispCompiler.Correctness.FullImageConsReadResources

/- Actual CMP DL retirement preserves frame and event readiness.
aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_native_cmp_dl_returned_frame (profiles : ExecutionData.Profiles)
    (queued : Bool) (site : Nat) (immediate : Byte) (before : InputControl.State Memory) :
    (fullImageNativeCmpDlReturned queued profiles site immediate before).bus.machine.arch = fullImageNativeCmpDlArch immediate before.bus.machine.arch ∧
    (fullImageNativeCmpDlReturned queued profiles site immediate before).bus.machine.prefetch = (fullImageNativeCmpDlConsumed queued before.bus.machine site).prefetch ∧
    (fullImageNativeCmpDlReturned queued profiles site immediate before).bus.machine.arch.regs = before.bus.machine.arch.regs ∧
    (fullImageNativeCmpDlReturned queued profiles site immediate before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImageNativeCmpDlReturned queued profiles site immediate before).bus.machine.arch.memory = before.bus.machine.arch.memory ∧
    (fullImageNativeCmpDlReturned queued profiles site immediate before).bus.machine.arch.ip = before.bus.machine.arch.ip+3 ∧
    (fullImageNativeCmpDlReturned queued profiles site immediate before).world = before.bus.machine.arch.memory ∧
    (fullImageNativeCmpDlReturned queued profiles site immediate before).inputs = before.inputs := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageNativeCmpDlReturned,fullImageNativeCmpDlRetired,fullImageNativeCmpDlData,fullImageNativeCmpDlConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_native_cmp_dl_returned_control (profiles : ExecutionData.Profiles)
    (queued : Bool) (site : Nat) (immediate : Byte) (before : InputControl.State Memory) :
    (fullImageNativeCmpDlReturned queued profiles site immediate before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageNativeCmpDlReturned queued profiles site immediate before).bus.machine.mode = .running ∧
    (fullImageNativeCmpDlReturned queued profiles site immediate before).previousReset = before.previousReset ∧
    (fullImageNativeCmpDlReturned queued profiles site immediate before).phase = before.phase ∧
    (fullImageNativeCmpDlReturned queued profiles site immediate before).bus.cycleActive = before.bus.cycleActive ∧
    (fullImageNativeCmpDlReturned queued profiles site immediate before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageNativeCmpDlReturned queued profiles site immediate before).bus.machine.locked = false ∧
    (fullImageNativeCmpDlReturned queued profiles site immediate before).bus.machine.pending.nmi = before.bus.machine.pending.nmi ∧
    (fullImageNativeCmpDlReturned queued profiles site immediate before).bus.machine.arch.flags.trap = before.bus.machine.arch.flags.trap := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageNativeCmpDlReturned,fullImageNativeCmpDlRetired,fullImageNativeCmpDlData,fullImageNativeCmpDlConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_native_cmp_dl_returned_decision (profiles : ExecutionData.Profiles)
    (queued : Bool) (site : Nat) (immediate : Byte) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageNativeCmpDlReturned queued profiles site immediate before).bus.machine.arch.flags
      (fullImageNativeCmpDlReturned queued profiles site immediate before).bus.machine.pending
      (fullImageNativeCmpDlReturned queued profiles site immediate before).bus.machine.recognition
      (fullImageNativeCmpDlReturned queued profiles site immediate before).inputs.intr = .executeNext := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageNativeCmpDlReturned,fullImageNativeCmpDlRetired,fullImageNativeCmpDlData,fullImageNativeCmpDlConsumed,even,ite_true,Bool.false_eq_true,ite_false]
  all_goals
    cases sampling : profiles.trapSampling <;>
      simp [InputControl.afterInstruction,ExecutionPhases.retire,ExecutionPhases.begin,
        fullImageFreshTwoConsumed,fullImageFreshTripleConsumed,fullImageFreshOddTripleConsumed,fullImageFreshOddPairConsumed,fullImageGcPairConsumed,Prefetch.consume,fullImageNativeCmpDlDecoded,
        Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.trapAt,
        Retirement.windowFor,ExecutionData.beginInstruction,fullImageNativeCmpDlArch,ExecutionData.advance,
        ArithmeticBus.flagged,OperandBus.refresh,Arithmetic.aluFlags,Arithmetic.carryFlags,
        InterruptControl.chooseBoundary,SectorLisp.X86.setIp,sampling,noNmi,noIntr,noTrap]

theorem fullImage_native_cmp_dl_returned_noGrant (profiles : ExecutionData.Profiles)
    (queued : Bool) (site : Nat) (immediate : Byte) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageNativeCmpDlReturned queued profiles site immediate before).bus
      (fullImageNativeCmpDlReturned queued profiles site immediate before).inputs.hold = none := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageNativeCmpDlReturned,fullImageNativeCmpDlRetired,fullImageNativeCmpDlData,fullImageNativeCmpDlConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;>
    simpa [BusControl.grantDecision,InputControl.afterInstruction,ExecutionPhases.retire,fullImageNativeCmpDlDecoded,
      Retirement.finishData,Retirement.needsQueueReset,ExecutionPhases.begin,ExecutionData.beginInstruction,
      fullImageFreshTwoConsumed,fullImageFreshTripleConsumed,fullImageFreshOddTripleConsumed,fullImageFreshOddPairConsumed,fullImageGcPairConsumed,Prefetch.consume,unlocked] using noGrant

theorem fullImage_native_cmp_dl_returned_ready (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat) (immediate : Byte)
    (before : InputControl.State Memory) (pre : FullImageNativeEventReady before before) :
    FullImageNativeEventReady before (fullImageNativeCmpDlReturned queued profiles site immediate before) := by
  obtain ⟨arch,prefetch,regs,segments,memory,ip,world,inputs⟩ := fullImage_native_cmp_dl_returned_frame profiles queued site immediate before
  obtain ⟨owner,running,reset,phase,idle,ack,unlocked,nmi,trap⟩ := fullImage_native_cmp_dl_returned_control profiles queued site immediate before
  exact ⟨world.trans memory.symm,inputs,owner.trans pre.owner,running,by rw [inputs];exact pre.noReset,reset.trans pre.previousReset,
    phase.trans pre.boundary,idle.trans pre.idle,ack.trans pre.acknowledge,unlocked,nmi.trans pre.noNmi,by rw [inputs];exact pre.noIntr,
    trap.trans pre.noTrap,fullImage_native_cmp_dl_returned_noGrant profiles queued site immediate before pre.unlocked pre.noGrant,
    fullImage_native_cmp_dl_returned_decision profiles queued site immediate before pre.noNmi pre.noIntr pre.noTrap⟩

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullImage_native_cmp_dl_returned_ready
