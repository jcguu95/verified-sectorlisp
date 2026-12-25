/- Concrete MOV BX immediate event proof for the actual native prologue.
   Derived from the read exact MOV AX source with changed opcode/register.
   The AX call-pre execution wrapper is intentionally not copied because BX
   establishes its initial value before that contract.
   Aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageNativeMoveBxCore
import SlispCompiler.Correctness.FullImageReadonlyRegisterFrame

set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_native_move_bx_returned_frame (profiles : ExecutionData.Profiles)
    (queued : Bool) (site : Nat) (immediate : Word) (before : InputControl.State Memory) :
    (fullImageNativeMoveBxReturned queued profiles site immediate before).bus.machine.arch = fullImageNativeMoveBxArch immediate before.bus.machine.arch ∧
    (fullImageNativeMoveBxReturned queued profiles site immediate before).bus.machine.prefetch = (fullImageNativeMoveBxConsumed queued before.bus.machine site).prefetch ∧
    (fullImageNativeMoveBxReturned queued profiles site immediate before).bus.machine.arch.regs = (SectorLisp.X86.setReg before.bus.machine.arch .bx immediate).regs ∧
    (fullImageNativeMoveBxReturned queued profiles site immediate before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImageNativeMoveBxReturned queued profiles site immediate before).bus.machine.arch.memory = before.bus.machine.arch.memory ∧
    (fullImageNativeMoveBxReturned queued profiles site immediate before).bus.machine.arch.ip = before.bus.machine.arch.ip+3 ∧
    (fullImageNativeMoveBxReturned queued profiles site immediate before).world = before.bus.machine.arch.memory ∧
    (fullImageNativeMoveBxReturned queued profiles site immediate before).inputs = before.inputs := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageNativeMoveBxReturned,fullImageNativeMoveBxRetired,fullImageNativeMoveBxData,fullImageNativeMoveBxConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_native_move_bx_returned_control (profiles : ExecutionData.Profiles)
    (queued : Bool) (site : Nat) (immediate : Word) (before : InputControl.State Memory) :
    (fullImageNativeMoveBxReturned queued profiles site immediate before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageNativeMoveBxReturned queued profiles site immediate before).bus.machine.mode = .running ∧
    (fullImageNativeMoveBxReturned queued profiles site immediate before).previousReset = before.previousReset ∧
    (fullImageNativeMoveBxReturned queued profiles site immediate before).phase = before.phase ∧
    (fullImageNativeMoveBxReturned queued profiles site immediate before).bus.cycleActive = before.bus.cycleActive ∧
    (fullImageNativeMoveBxReturned queued profiles site immediate before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageNativeMoveBxReturned queued profiles site immediate before).bus.machine.locked = false ∧
    (fullImageNativeMoveBxReturned queued profiles site immediate before).bus.machine.pending.nmi = before.bus.machine.pending.nmi ∧
    (fullImageNativeMoveBxReturned queued profiles site immediate before).bus.machine.arch.flags.trap = before.bus.machine.arch.flags.trap := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageNativeMoveBxReturned,fullImageNativeMoveBxRetired,fullImageNativeMoveBxData,fullImageNativeMoveBxConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_native_move_bx_returned_decision (profiles : ExecutionData.Profiles)
    (queued : Bool) (site : Nat) (immediate : Word) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageNativeMoveBxReturned queued profiles site immediate before).bus.machine.arch.flags
      (fullImageNativeMoveBxReturned queued profiles site immediate before).bus.machine.pending
      (fullImageNativeMoveBxReturned queued profiles site immediate before).bus.machine.recognition
      (fullImageNativeMoveBxReturned queued profiles site immediate before).inputs.intr = .executeNext := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageNativeMoveBxReturned,fullImageNativeMoveBxRetired,fullImageNativeMoveBxData,fullImageNativeMoveBxConsumed,even,ite_true,Bool.false_eq_true,ite_false]
  all_goals
    cases sampling : profiles.trapSampling <;>
      simp [InputControl.afterInstruction,ExecutionPhases.retire,ExecutionPhases.begin,
        fullImageFreshTwoConsumed,fullImageFreshTripleConsumed,fullImageFreshOddTripleConsumed,fullImageFreshOddPairConsumed,fullImageGcPairConsumed,Prefetch.consume,fullImageNativeMoveBxDecoded,
        Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.trapAt,
        Retirement.windowFor,ExecutionData.beginInstruction,fullImageNativeMoveBxArch,SectorLisp.X86.RuntimeCore.execute,SectorLisp.X86.setReg,
        
        InterruptControl.chooseBoundary,SectorLisp.X86.setIp,sampling,noNmi,noIntr,noTrap]

theorem fullImage_native_move_bx_returned_noGrant (profiles : ExecutionData.Profiles)
    (queued : Bool) (site : Nat) (immediate : Word) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageNativeMoveBxReturned queued profiles site immediate before).bus
      (fullImageNativeMoveBxReturned queued profiles site immediate before).inputs.hold = none := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageNativeMoveBxReturned,fullImageNativeMoveBxRetired,fullImageNativeMoveBxData,fullImageNativeMoveBxConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;>
    simpa [BusControl.grantDecision,InputControl.afterInstruction,ExecutionPhases.retire,fullImageNativeMoveBxDecoded,
      Retirement.finishData,Retirement.needsQueueReset,ExecutionPhases.begin,ExecutionData.beginInstruction,
      fullImageFreshTwoConsumed,fullImageFreshTripleConsumed,fullImageFreshOddTripleConsumed,fullImageFreshOddPairConsumed,fullImageGcPairConsumed,Prefetch.consume,unlocked] using noGrant

theorem fullImage_native_move_bx_returned_ready (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat) (immediate : Word)
    (before : InputControl.State Memory) (pre : FullImageNativeEventReady before before) :
    FullImageNativeEventReady before (fullImageNativeMoveBxReturned queued profiles site immediate before) := by
  obtain ⟨arch,prefetch,regs,segments,memory,ip,world,inputs⟩ := fullImage_native_move_bx_returned_frame profiles queued site immediate before
  obtain ⟨owner,running,reset,phase,idle,ack,unlocked,nmi,trap⟩ := fullImage_native_move_bx_returned_control profiles queued site immediate before
  exact ⟨world.trans memory.symm,inputs,owner.trans pre.owner,running,by rw [inputs];exact pre.noReset,reset.trans pre.previousReset,
    phase.trans pre.boundary,idle.trans pre.idle,ack.trans pre.acknowledge,unlocked,nmi.trans pre.noNmi,by rw [inputs];exact pre.noIntr,
    trap.trans pre.noTrap,fullImage_native_move_bx_returned_noGrant profiles queued site immediate before pre.unlocked pre.noGrant,
    fullImage_native_move_bx_returned_decision profiles queued site immediate before pre.noNmi pre.noIntr pre.noTrap⟩


end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullImage_native_move_bx_returned_frame
#print axioms SlispCompiler.Correctness.fullImage_native_move_bx_returned_control
#print axioms SlispCompiler.Correctness.fullImage_native_move_bx_returned_decision
#print axioms SlispCompiler.Correctness.fullImage_native_move_bx_returned_noGrant
#print axioms SlispCompiler.Correctness.fullImage_native_move_bx_returned_ready
