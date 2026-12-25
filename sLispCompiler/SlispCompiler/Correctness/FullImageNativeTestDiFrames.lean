import SlispCompiler.Correctness.FullImageNativeTestDiCore
import SlispCompiler.Correctness.FullImageConsReadResources

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_native_test_di_returned_frame (profiles : ExecutionData.Profiles)
    (queued : Bool) (site : Nat) (auxiliary : Bool) (before : InputControl.State Memory) :
    (fullImageNativeTestDiReturned queued profiles site auxiliary before).bus.machine.arch = fullImageNativeTestDiArch auxiliary before.bus.machine.arch ∧
    (fullImageNativeTestDiReturned queued profiles site auxiliary before).bus.machine.prefetch = (fullImageNativeTestDiConsumed queued before.bus.machine site).prefetch ∧
    (fullImageNativeTestDiReturned queued profiles site auxiliary before).bus.machine.arch.regs = before.bus.machine.arch.regs ∧
    (fullImageNativeTestDiReturned queued profiles site auxiliary before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImageNativeTestDiReturned queued profiles site auxiliary before).bus.machine.arch.memory = before.bus.machine.arch.memory ∧
    (fullImageNativeTestDiReturned queued profiles site auxiliary before).bus.machine.arch.ip = before.bus.machine.arch.ip+2 ∧
    (fullImageNativeTestDiReturned queued profiles site auxiliary before).world = before.bus.machine.arch.memory ∧
    (fullImageNativeTestDiReturned queued profiles site auxiliary before).inputs = before.inputs := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageNativeTestDiReturned,fullImageNativeTestDiRetired,fullImageNativeTestDiData,fullImageNativeTestDiConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_native_test_di_returned_control (profiles : ExecutionData.Profiles)
    (queued : Bool) (site : Nat) (auxiliary : Bool) (before : InputControl.State Memory) :
    (fullImageNativeTestDiReturned queued profiles site auxiliary before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageNativeTestDiReturned queued profiles site auxiliary before).bus.machine.mode = .running ∧
    (fullImageNativeTestDiReturned queued profiles site auxiliary before).previousReset = before.previousReset ∧
    (fullImageNativeTestDiReturned queued profiles site auxiliary before).phase = before.phase ∧
    (fullImageNativeTestDiReturned queued profiles site auxiliary before).bus.cycleActive = before.bus.cycleActive ∧
    (fullImageNativeTestDiReturned queued profiles site auxiliary before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageNativeTestDiReturned queued profiles site auxiliary before).bus.machine.locked = false ∧
    (fullImageNativeTestDiReturned queued profiles site auxiliary before).bus.machine.pending.nmi = before.bus.machine.pending.nmi ∧
    (fullImageNativeTestDiReturned queued profiles site auxiliary before).bus.machine.arch.flags.trap = before.bus.machine.arch.flags.trap := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageNativeTestDiReturned,fullImageNativeTestDiRetired,fullImageNativeTestDiData,fullImageNativeTestDiConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_native_test_di_returned_decision (profiles : ExecutionData.Profiles)
    (queued : Bool) (site : Nat) (auxiliary : Bool) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageNativeTestDiReturned queued profiles site auxiliary before).bus.machine.arch.flags
      (fullImageNativeTestDiReturned queued profiles site auxiliary before).bus.machine.pending
      (fullImageNativeTestDiReturned queued profiles site auxiliary before).bus.machine.recognition
      (fullImageNativeTestDiReturned queued profiles site auxiliary before).inputs.intr = .executeNext := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageNativeTestDiReturned,fullImageNativeTestDiRetired,fullImageNativeTestDiData,fullImageNativeTestDiConsumed,even,ite_true,Bool.false_eq_true,ite_false]
  all_goals
    cases sampling : profiles.trapSampling <;>
      simp [InputControl.afterInstruction,ExecutionPhases.retire,ExecutionPhases.begin,
        fullImageFreshTwoConsumed,fullImageFreshTripleConsumed,fullImageFreshOddTripleConsumed,fullImageFreshOddPairConsumed,fullImageGcPairConsumed,Prefetch.consume,fullImageTestDiDecoded,
        Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.trapAt,
        Retirement.windowFor,ExecutionData.beginInstruction,fullImageNativeTestDiArch,fullImageTestDiArch,ExecutionData.advance,
        ArithmeticBus.flagged,OperandBus.refresh,Arithmetic.testFlags,Arithmetic.logicFlags,
        InterruptControl.chooseBoundary,SectorLisp.X86.setIp,sampling,noNmi,noIntr,noTrap]

theorem fullImage_native_test_di_returned_noGrant (profiles : ExecutionData.Profiles)
    (queued : Bool) (site : Nat) (auxiliary : Bool) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageNativeTestDiReturned queued profiles site auxiliary before).bus
      (fullImageNativeTestDiReturned queued profiles site auxiliary before).inputs.hold = none := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageNativeTestDiReturned,fullImageNativeTestDiRetired,fullImageNativeTestDiData,fullImageNativeTestDiConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;>
    simpa [BusControl.grantDecision,InputControl.afterInstruction,ExecutionPhases.retire,fullImageTestDiDecoded,
      Retirement.finishData,Retirement.needsQueueReset,ExecutionPhases.begin,ExecutionData.beginInstruction,
      fullImageFreshTwoConsumed,fullImageFreshTripleConsumed,fullImageFreshOddTripleConsumed,fullImageFreshOddPairConsumed,fullImageGcPairConsumed,Prefetch.consume,unlocked] using noGrant

theorem fullImage_native_test_di_returned_ready (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat) (auxiliary : Bool)
    (before : InputControl.State Memory) (pre : FullImageNativeEventReady before before) :
    FullImageNativeEventReady before (fullImageNativeTestDiReturned queued profiles site auxiliary before) := by
  obtain ⟨arch,prefetch,regs,segments,memory,ip,world,inputs⟩ := fullImage_native_test_di_returned_frame profiles queued site auxiliary before
  obtain ⟨owner,running,reset,phase,idle,ack,unlocked,nmi,trap⟩ := fullImage_native_test_di_returned_control profiles queued site auxiliary before
  exact ⟨world.trans memory.symm,inputs,owner.trans pre.owner,running,by rw [inputs];exact pre.noReset,reset.trans pre.previousReset,
    phase.trans pre.boundary,idle.trans pre.idle,ack.trans pre.acknowledge,unlocked,nmi.trans pre.noNmi,by rw [inputs];exact pre.noIntr,
    trap.trans pre.noTrap,fullImage_native_test_di_returned_noGrant profiles queued site auxiliary before pre.unlocked pre.noGrant,
    fullImage_native_test_di_returned_decision profiles queued site auxiliary before pre.noNmi pre.noIntr pre.noTrap⟩

/-- Arbitrary-word TEST AX execution preserves full source/resources and actual
control while retaining exactly the RAM-derived prefetch state. -/
theorem fullImage_native_test_di_execution (queued : Bool) {site : Nat} {auxiliary : Bool}
    {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {limit reserve : Nat} {localEnvironment : Ptr} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (bytes : FullImageNativeTestDiBytes before.bus.machine site)
    (fixed : before.bus.machine.arch.segments .cs=0x2000) (bound : site+2≤65536) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site)
    (queue : before.bus.machine.prefetch.bytes=if queued then [0x85] else [])
    (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued=true → site%2=1) (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final : InputControl.State Memory, ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch=SectorLisp.X86.RuntimeCore.execute auxiliary fullImageTestDiInstruction 2 before.bus.machine.arch ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      final.bus.machine.prefetch=(fullImageNativeTestDiConsumed queued before.bus.machine site).prefetch ∧
      (∀ offset : Word, SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageNativeEventReady before final := by
  let final := fullImageNativeTestDiReturned queued profiles site auxiliary before
  have run := fullImage_native_test_di_event_step (auxiliary := auxiliary) queued profiles haltProfile waitProfile bytes fixed bound queue next oddQueued ready.owner
    platform ready.world ready.running ready.noReset ready.previousReset ready.boundary ready.idle ready.acknowledge ready.decision
  have core := fullImage_native_test_di_returned_core queued profiles site auxiliary before bytes entry
  obtain ⟨arch,prefetch,regs,segments,memory,ip,world,inputs⟩ := fullImage_native_test_di_returned_frame profiles queued site auxiliary before
  have direction : final.bus.machine.arch.flags.direction=before.bus.machine.arch.flags.direction := by rw [arch];rfl
  have common := pre.readonly_control memory segments regs direction
  have loaded : DataBytesLoaded image final.bus.machine.arch := by intro i byte member;rw [memory];exact data i byte member
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    unfold SectorLisp.X86.loadWord;rw [memory,segments]
  exact ⟨final,_,run,core,arch.trans (fullImage_native_test_di_arch _ _),common,loaded,prefetch,words,
    fullImage_native_test_di_returned_ready queued profiles site auxiliary before ready⟩

end SlispCompiler.Correctness
