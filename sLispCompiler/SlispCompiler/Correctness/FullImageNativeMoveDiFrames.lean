import SlispCompiler.Correctness.FullImageNativeMoveDiCore
import SlispCompiler.Correctness.FullImageReadonlyRegisterFrame

set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_native_move_di_returned_frame (profiles : ExecutionData.Profiles)
    (queued : Bool) (site : Nat) (immediate : Word) (before : InputControl.State Memory) :
    (fullImageNativeMoveDiReturned queued profiles site immediate before).bus.machine.arch = fullImageNativeMoveDiArch immediate before.bus.machine.arch ∧
    (fullImageNativeMoveDiReturned queued profiles site immediate before).bus.machine.prefetch = (fullImageNativeMoveDiConsumed queued before.bus.machine site).prefetch ∧
    (fullImageNativeMoveDiReturned queued profiles site immediate before).bus.machine.arch.regs = (SectorLisp.X86.setReg before.bus.machine.arch .di immediate).regs ∧
    (fullImageNativeMoveDiReturned queued profiles site immediate before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImageNativeMoveDiReturned queued profiles site immediate before).bus.machine.arch.memory = before.bus.machine.arch.memory ∧
    (fullImageNativeMoveDiReturned queued profiles site immediate before).bus.machine.arch.ip = before.bus.machine.arch.ip+3 ∧
    (fullImageNativeMoveDiReturned queued profiles site immediate before).world = before.bus.machine.arch.memory ∧
    (fullImageNativeMoveDiReturned queued profiles site immediate before).inputs = before.inputs := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageNativeMoveDiReturned,fullImageNativeMoveDiRetired,fullImageNativeMoveDiData,fullImageNativeMoveDiConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_native_move_di_returned_control (profiles : ExecutionData.Profiles)
    (queued : Bool) (site : Nat) (immediate : Word) (before : InputControl.State Memory) :
    (fullImageNativeMoveDiReturned queued profiles site immediate before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageNativeMoveDiReturned queued profiles site immediate before).bus.machine.mode = .running ∧
    (fullImageNativeMoveDiReturned queued profiles site immediate before).previousReset = before.previousReset ∧
    (fullImageNativeMoveDiReturned queued profiles site immediate before).phase = before.phase ∧
    (fullImageNativeMoveDiReturned queued profiles site immediate before).bus.cycleActive = before.bus.cycleActive ∧
    (fullImageNativeMoveDiReturned queued profiles site immediate before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageNativeMoveDiReturned queued profiles site immediate before).bus.machine.locked = false ∧
    (fullImageNativeMoveDiReturned queued profiles site immediate before).bus.machine.pending.nmi = before.bus.machine.pending.nmi ∧
    (fullImageNativeMoveDiReturned queued profiles site immediate before).bus.machine.arch.flags.trap = before.bus.machine.arch.flags.trap := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageNativeMoveDiReturned,fullImageNativeMoveDiRetired,fullImageNativeMoveDiData,fullImageNativeMoveDiConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_native_move_di_returned_decision (profiles : ExecutionData.Profiles)
    (queued : Bool) (site : Nat) (immediate : Word) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageNativeMoveDiReturned queued profiles site immediate before).bus.machine.arch.flags
      (fullImageNativeMoveDiReturned queued profiles site immediate before).bus.machine.pending
      (fullImageNativeMoveDiReturned queued profiles site immediate before).bus.machine.recognition
      (fullImageNativeMoveDiReturned queued profiles site immediate before).inputs.intr = .executeNext := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageNativeMoveDiReturned,fullImageNativeMoveDiRetired,fullImageNativeMoveDiData,fullImageNativeMoveDiConsumed,even,ite_true,Bool.false_eq_true,ite_false]
  all_goals
    cases sampling : profiles.trapSampling <;>
      simp [InputControl.afterInstruction,ExecutionPhases.retire,ExecutionPhases.begin,
        fullImageFreshTwoConsumed,fullImageFreshTripleConsumed,fullImageFreshOddTripleConsumed,fullImageFreshOddPairConsumed,fullImageGcPairConsumed,Prefetch.consume,fullImageNativeMoveDiDecoded,
        Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.trapAt,
        Retirement.windowFor,ExecutionData.beginInstruction,fullImageNativeMoveDiArch,SectorLisp.X86.RuntimeCore.execute,SectorLisp.X86.setReg,ExecutionData.advance,
        ArithmeticBus.flagged,OperandBus.refresh,Arithmetic.aluFlags,Arithmetic.carryFlags,
        InterruptControl.chooseBoundary,SectorLisp.X86.setIp,sampling,noNmi,noIntr,noTrap]

theorem fullImage_native_move_di_returned_noGrant (profiles : ExecutionData.Profiles)
    (queued : Bool) (site : Nat) (immediate : Word) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageNativeMoveDiReturned queued profiles site immediate before).bus
      (fullImageNativeMoveDiReturned queued profiles site immediate before).inputs.hold = none := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageNativeMoveDiReturned,fullImageNativeMoveDiRetired,fullImageNativeMoveDiData,fullImageNativeMoveDiConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;>
    simpa [BusControl.grantDecision,InputControl.afterInstruction,ExecutionPhases.retire,fullImageNativeMoveDiDecoded,
      Retirement.finishData,Retirement.needsQueueReset,ExecutionPhases.begin,ExecutionData.beginInstruction,
      fullImageFreshTwoConsumed,fullImageFreshTripleConsumed,fullImageFreshOddTripleConsumed,fullImageFreshOddPairConsumed,fullImageGcPairConsumed,Prefetch.consume,unlocked] using noGrant

theorem fullImage_native_move_di_returned_ready (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat) (immediate : Word)
    (before : InputControl.State Memory) (pre : FullImageNativeEventReady before before) :
    FullImageNativeEventReady before (fullImageNativeMoveDiReturned queued profiles site immediate before) := by
  obtain ⟨arch,prefetch,regs,segments,memory,ip,world,inputs⟩ := fullImage_native_move_di_returned_frame profiles queued site immediate before
  obtain ⟨owner,running,reset,phase,idle,ack,unlocked,nmi,trap⟩ := fullImage_native_move_di_returned_control profiles queued site immediate before
  exact ⟨world.trans memory.symm,inputs,owner.trans pre.owner,running,by rw [inputs];exact pre.noReset,reset.trans pre.previousReset,
    phase.trans pre.boundary,idle.trans pre.idle,ack.trans pre.acknowledge,unlocked,nmi.trans pre.noNmi,by rw [inputs];exact pre.noIntr,
    trap.trans pre.noTrap,fullImage_native_move_di_returned_noGrant profiles queued site immediate before pre.unlocked pre.noGrant,
    fullImage_native_move_di_returned_decision profiles queued site immediate before pre.noNmi pre.noIntr pre.noTrap⟩

theorem fullImage_native_move_di_live_execution (queued : Bool) {site : Nat} {immediate : Word}
    {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {limit reserve : Nat} {localEnvironment : Ptr} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (bytes : FullImageNativeMoveDiBytes before.bus.machine site immediate)
    (fixed : before.bus.machine.arch.segments .cs=0x2000) (bound : site+3≤65536) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site)
    (queue : before.bus.machine.prefetch.bytes=if queued then [0xbf] else [])
    (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued=true → site%2=1) (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final : InputControl.State Memory, ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch=SectorLisp.X86.RuntimeCore.execute false (.moveWordImmediate .di immediate) 3 before.bus.machine.arch ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.prefetch=(fullImageNativeMoveDiConsumed queued before.bus.machine site).prefetch ∧
      (∀ offset : Word, SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageNativeEventReady before final := by
  let final := fullImageNativeMoveDiReturned queued profiles site immediate before
  have run := fullImage_native_move_di_event_step queued profiles haltProfile waitProfile bytes fixed bound queue next oddQueued ready.owner
    platform ready.world ready.running ready.noReset ready.previousReset ready.boundary ready.idle ready.acknowledge ready.decision
  have core := fullImage_native_move_di_returned_core queued profiles site immediate before bytes entry
  obtain ⟨arch,prefetch,regs,segments,memory,ip,world,inputs⟩ := fullImage_native_move_di_returned_frame profiles queued site immediate before
  have direction : final.bus.machine.arch.flags.direction=before.bus.machine.arch.flags.direction := by rw [arch];rfl
  have common := pre.readonly_register_frame memory segments
    (by rw [regs];rfl) (by rw [regs];rfl) (by rw [regs];rfl)
    (by rw [regs];rfl) (by rw [regs];rfl) direction
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    unfold SectorLisp.X86.loadWord;rw [memory,segments]
  exact ⟨final,_,run,core,arch.trans (fullImage_native_move_di_arch _ _),common,memory,segments,prefetch,words,
    fullImage_native_move_di_returned_ready queued profiles site immediate before ready⟩



end SlispCompiler.Correctness
