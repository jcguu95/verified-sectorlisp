import SlispCompiler.Correctness.FullImageRead22NulEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
/- Preserve actual post-write control for the following XCHG/RET.
aided by Muse Spark and Codex. -/
theorem fullImage_read22_nul_returned_control (queued : Bool) (site : Nat) (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) :
    (fullImageRead22NulReturned queued profiles site before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageRead22NulReturned queued profiles site before).bus.machine.mode = .running ∧
    (fullImageRead22NulReturned queued profiles site before).previousReset = before.previousReset ∧
    (fullImageRead22NulReturned queued profiles site before).phase = before.phase ∧
    (fullImageRead22NulReturned queued profiles site before).bus.cycleActive = before.bus.cycleActive ∧
    (fullImageRead22NulReturned queued profiles site before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageRead22NulReturned queued profiles site before).bus.machine.locked = false ∧
    (fullImageRead22NulReturned queued profiles site before).bus.machine.pending.nmi = before.bus.machine.pending.nmi ∧
    (fullImageRead22NulReturned queued profiles site before).bus.machine.arch.flags.trap = before.bus.machine.arch.flags.trap := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageRead22NulReturned,fullImageRead22NulRetired,fullImageRead22NulWritten,fullImageRead22NulData,fullImageRead22NulConsumed,even,Bool.false_eq_true,↓reduceIte]
  all_goals exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_read22_nul_returned_decision (queued : Bool) (site : Nat) (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageRead22NulReturned queued profiles site before).bus.machine.arch.flags
      (fullImageRead22NulReturned queued profiles site before).bus.machine.pending
      (fullImageRead22NulReturned queued profiles site before).bus.machine.recognition
      (fullImageRead22NulReturned queued profiles site before).inputs.intr = .executeNext := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageRead22NulReturned,fullImageRead22NulRetired,fullImageRead22NulWritten,fullImageRead22NulData,fullImageRead22NulConsumed,even,Bool.false_eq_true,↓reduceIte]
  all_goals cases sampling : profiles.trapSampling <;>
      simp [InputControl.afterInstruction,ExecutionPhases.retire,ExecutionPhases.begin,ExecutionPhases.refreshed,
        fullImageGcPairConsumed,fullImageFreshTwoConsumed,fullImageFreshOddPairConsumed,fullImageRead22NulDecoded,
        Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.trapAt,
        Retirement.windowFor,ExecutionData.beginInstruction,fullImageRead22NulArch,OperandBus.refresh,OperandBus.ramPlatform,ExecutionData.advance,

        InterruptControl.chooseBoundary,SectorLisp.X86.setIp,sampling,noNmi,noIntr,noTrap]

theorem fullImage_read22_nul_returned_noGrant (queued : Bool) (site : Nat) (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageRead22NulReturned queued profiles site before).bus
      (fullImageRead22NulReturned queued profiles site before).inputs.hold = none := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageRead22NulReturned,fullImageRead22NulRetired,fullImageRead22NulWritten,fullImageRead22NulData,fullImageRead22NulConsumed,even,Bool.false_eq_true,↓reduceIte]
  all_goals simpa [fullImageRead22NulReturned,fullImageRead22NulRetired,fullImageRead22NulData,fullImageRead22NulWritten,BusControl.grantDecision,InputControl.afterInstruction,ExecutionPhases.retire,fullImageRead22NulDecoded,
      Retirement.finishData,Retirement.needsQueueReset,ExecutionPhases.begin,ExecutionPhases.refreshed,ExecutionData.beginInstruction,
      fullImageGcPairConsumed,fullImageFreshTwoConsumed,fullImageFreshOddPairConsumed,unlocked] using noGrant

theorem fullImage_read22_nul_returned_ready (queued : Bool) (site : Nat) (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) (pre : FullImageNativeEventReady before before) :
    FullImageNativeEventReady before (fullImageRead22NulReturned queued profiles site before) := by
  obtain ⟨owner,running,reset,phase,idle,ack,unlocked,nmi,trap⟩ := fullImage_read22_nul_returned_control queued site profiles before
  exact ⟨rfl,rfl,owner.trans pre.owner,running,pre.noReset,reset.trans pre.previousReset,
    phase.trans pre.boundary,idle.trans pre.idle,ack.trans pre.acknowledge,unlocked,nmi.trans pre.noNmi,pre.noIntr,
    trap.trans pre.noTrap,fullImage_read22_nul_returned_noGrant queued site profiles before pre.unlocked pre.noGrant,
    fullImage_read22_nul_returned_decision queued site profiles before pre.noNmi pre.noIntr pre.noTrap⟩

end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_read22_nul_returned_control
#print axioms SlispCompiler.Correctness.fullImage_read22_nul_returned_decision
#print axioms SlispCompiler.Correctness.fullImage_read22_nul_returned_noGrant
#print axioms SlispCompiler.Correctness.fullImage_read22_nul_returned_ready
