import SlispCompiler.Correctness.FullImageXchgSiQueuedEvents
import SlispCompiler.Correctness.FullImageRead22NulCacheViewEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Both actual AX/SI routes preserve the original resource view and readiness.
aided by Muse Spark and Codex. -/
def fullImageRead22XchgReturned (queued : Bool) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :=
  if queued then fullImageXchgSiQueuedReturned profiles before else fullImageXchgSiFreshReturned profiles before

theorem fullImage_read22_xchg_arch (queued : Bool) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImageRead22XchgReturned queued profiles before).bus.machine.arch=nativeGetTokenExchange before.bus.machine.arch := by
  cases queued <;> rfl

theorem fullImage_read22_xchg_bp_commute (before : ArchitecturalState) (cache : Word) :
    nativeGetTokenExchange (SectorLisp.X86.setReg before .bp cache)=
      SectorLisp.X86.setReg (nativeGetTokenExchange before) .bp cache := by
  change SectorLisp.X86.execute (.xchgReg .ax .si) 1 (SectorLisp.X86.setReg before .bp cache)=
    SectorLisp.X86.setReg (SectorLisp.X86.execute (.xchgReg .ax .si) 1 before) .bp cache
  simp [SectorLisp.X86.execute,SectorLisp.X86.setIp,SectorLisp.X86.setReg]
  funext reg
  cases reg <;> rfl

theorem fullImage_read22_xchg_ready (queued : Bool) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (pre : FullImageNativeEventReady before before) : FullImageNativeEventReady before (fullImageRead22XchgReturned queued profiles before) := by
  cases queued
  · obtain ⟨owner,running,reset,phase,idle,ack,unlocked,nmi⟩ := fullImage_xchg_si_fresh_returned_control profiles before
    exact ⟨rfl,rfl,owner.trans pre.owner,running,pre.noReset,reset.trans pre.previousReset,phase.trans pre.boundary,
      idle.trans pre.idle,ack.trans pre.acknowledge,unlocked,nmi.trans pre.noNmi,pre.noIntr,pre.noTrap,
      fullImage_xchg_si_fresh_returned_noGrant profiles before pre.unlocked pre.noGrant,
      fullImage_xchg_si_fresh_returned_decision profiles before pre.noNmi pre.noIntr pre.noTrap⟩
  · obtain ⟨owner,running,reset,phase,idle,ack,unlocked,nmi⟩ := fullImage_xchg_si_queued_returned_control profiles before
    exact ⟨rfl,rfl,owner.trans pre.owner,running,pre.noReset,reset.trans pre.previousReset,phase.trans pre.boundary,
      idle.trans pre.idle,ack.trans pre.acknowledge,unlocked,nmi.trans pre.noNmi,pre.noIntr,pre.noTrap,
      fullImage_xchg_si_queued_returned_noGrant profiles before pre.unlocked pre.noGrant,
      fullImage_xchg_si_queued_returned_decision profiles before pre.noNmi pre.noIntr pre.noTrap⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_read22_xchg_arch
#print axioms SlispCompiler.Correctness.fullImage_read22_xchg_bp_commute
#print axioms SlispCompiler.Correctness.fullImage_read22_xchg_ready
