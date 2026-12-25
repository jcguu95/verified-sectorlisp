/- Actual MOV DX,BP parsing/event/CPU/control source, preserves true RAM and scheduler; DX now carries pending. Aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageRead180MovCore
import SlispCompiler.Correctness.FullImageReadonlyRegisterFrame

set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

theorem fullImage_read180_mov_returned_frame (profiles : ExecutionData.Profiles)
    (queued : Bool) (site : Nat) (before : InputControl.State Memory) :
    (fullImageRead180MovReturned queued profiles site before).bus.machine.arch = fullImageRead180MovArch before.bus.machine.arch ∧
    (fullImageRead180MovReturned queued profiles site before).bus.machine.prefetch = (fullImageRead180MovConsumed queued before.bus.machine site).prefetch ∧
    (fullImageRead180MovReturned queued profiles site before).bus.machine.arch.regs = (SectorLisp.X86.setReg before.bus.machine.arch .dx (before.bus.machine.arch.regs .bp)).regs ∧
    (fullImageRead180MovReturned queued profiles site before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImageRead180MovReturned queued profiles site before).bus.machine.arch.memory = before.bus.machine.arch.memory ∧
    (fullImageRead180MovReturned queued profiles site before).bus.machine.arch.ip = before.bus.machine.arch.ip+2 ∧
    (fullImageRead180MovReturned queued profiles site before).world = before.bus.machine.arch.memory ∧
    (fullImageRead180MovReturned queued profiles site before).inputs = before.inputs := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageRead180MovReturned,fullImageRead180MovRetired,fullImageRead180MovData,fullImageRead180MovConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_read180_mov_returned_control (profiles : ExecutionData.Profiles)
    (queued : Bool) (site : Nat) (before : InputControl.State Memory) :
    (fullImageRead180MovReturned queued profiles site before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageRead180MovReturned queued profiles site before).bus.machine.mode = .running ∧
    (fullImageRead180MovReturned queued profiles site before).previousReset = before.previousReset ∧
    (fullImageRead180MovReturned queued profiles site before).phase = before.phase ∧
    (fullImageRead180MovReturned queued profiles site before).bus.cycleActive = before.bus.cycleActive ∧
    (fullImageRead180MovReturned queued profiles site before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageRead180MovReturned queued profiles site before).bus.machine.locked = false ∧
    (fullImageRead180MovReturned queued profiles site before).bus.machine.pending.nmi = before.bus.machine.pending.nmi ∧
    (fullImageRead180MovReturned queued profiles site before).bus.machine.arch.flags.trap = before.bus.machine.arch.flags.trap := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageRead180MovReturned,fullImageRead180MovRetired,fullImageRead180MovData,fullImageRead180MovConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_read180_mov_returned_decision (profiles : ExecutionData.Profiles)
    (queued : Bool) (site : Nat) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageRead180MovReturned queued profiles site before).bus.machine.arch.flags
      (fullImageRead180MovReturned queued profiles site before).bus.machine.pending
      (fullImageRead180MovReturned queued profiles site before).bus.machine.recognition
      (fullImageRead180MovReturned queued profiles site before).inputs.intr = .executeNext := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageRead180MovReturned,fullImageRead180MovRetired,fullImageRead180MovData,fullImageRead180MovConsumed,even,ite_true,Bool.false_eq_true,ite_false]
  all_goals
    cases sampling : profiles.trapSampling <;>
      simp [InputControl.afterInstruction,ExecutionPhases.retire,ExecutionPhases.begin,
        fullImageFreshTwoConsumed,fullImageFreshOddPairConsumed,fullImageGcPairConsumed,fullImageRead180MovDecoded,
        Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.trapAt,
        Retirement.windowFor,ExecutionData.beginInstruction,fullImageRead180MovArch,SectorLisp.X86.RuntimeCore.execute,SectorLisp.X86.LogicCore.execute,SectorLisp.X86.FullCore.execute,SectorLisp.X86.execute,SectorLisp.X86.readOperand,SectorLisp.X86.writeOperand,SectorLisp.X86.setReg,

        InterruptControl.chooseBoundary,SectorLisp.X86.setIp,sampling,noNmi,noIntr,noTrap]

theorem fullImage_read180_mov_returned_noGrant (profiles : ExecutionData.Profiles)
    (queued : Bool) (site : Nat) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageRead180MovReturned queued profiles site before).bus
      (fullImageRead180MovReturned queued profiles site before).inputs.hold = none := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageRead180MovReturned,fullImageRead180MovRetired,fullImageRead180MovData,fullImageRead180MovConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;>
    simpa [BusControl.grantDecision,InputControl.afterInstruction,ExecutionPhases.retire,fullImageRead180MovDecoded,
      Retirement.finishData,Retirement.needsQueueReset,ExecutionPhases.begin,ExecutionData.beginInstruction,
      fullImageFreshTwoConsumed,fullImageFreshTripleConsumed,fullImageFreshOddTripleConsumed,fullImageFreshOddPairConsumed,fullImageGcPairConsumed,Prefetch.consume,unlocked] using noGrant

theorem fullImage_read180_mov_returned_ready (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat)
    (before : InputControl.State Memory) (pre : FullImageNativeEventReady before before) :
    FullImageNativeEventReady before (fullImageRead180MovReturned queued profiles site before) := by
  obtain ⟨arch,prefetch,regs,segments,memory,ip,world,inputs⟩ := fullImage_read180_mov_returned_frame profiles queued site before
  obtain ⟨owner,running,reset,phase,idle,ack,unlocked,nmi,trap⟩ := fullImage_read180_mov_returned_control profiles queued site before
  exact ⟨world.trans memory.symm,inputs,owner.trans pre.owner,running,by rw [inputs];exact pre.noReset,reset.trans pre.previousReset,
    phase.trans pre.boundary,idle.trans pre.idle,ack.trans pre.acknowledge,unlocked,nmi.trans pre.noNmi,by rw [inputs];exact pre.noIntr,
    trap.trans pre.noTrap,fullImage_read180_mov_returned_noGrant profiles queued site before pre.unlocked pre.noGrant,
    fullImage_read180_mov_returned_decision profiles queued site before pre.noNmi pre.noIntr pre.noTrap⟩


end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullImage_read180_mov_returned_frame

#print axioms SlispCompiler.Correctness.fullImage_read180_mov_returned_control

#print axioms SlispCompiler.Correctness.fullImage_read180_mov_returned_decision

#print axioms SlispCompiler.Correctness.fullImage_read180_mov_returned_noGrant

#print axioms SlispCompiler.Correctness.fullImage_read180_mov_returned_ready
