/- Actual native XOR DI,DI; aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageInternXorCore
import SlispCompiler.Correctness.FullImageReadonlyRegisterFrame

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_intern_xor_returned_frame (profiles : ExecutionData.Profiles)
    (queued : Bool) (site : Nat) (auxiliary : Bool) (before : InputControl.State Memory) :
    (fullImageInternXorReturned queued profiles site auxiliary before).bus.machine.arch = fullImageInternXorArch auxiliary before.bus.machine.arch ∧
    (fullImageInternXorReturned queued profiles site auxiliary before).bus.machine.prefetch = (fullImageInternXorConsumed queued before.bus.machine site).prefetch ∧
    (fullImageInternXorReturned queued profiles site auxiliary before).bus.machine.arch.regs = (SectorLisp.X86.setReg before.bus.machine.arch .di (before.bus.machine.arch.regs .di ^^^ before.bus.machine.arch.regs .di)).regs ∧
    (fullImageInternXorReturned queued profiles site auxiliary before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImageInternXorReturned queued profiles site auxiliary before).bus.machine.arch.memory = before.bus.machine.arch.memory ∧
    (fullImageInternXorReturned queued profiles site auxiliary before).bus.machine.arch.ip = before.bus.machine.arch.ip+2 ∧
    (fullImageInternXorReturned queued profiles site auxiliary before).world = before.bus.machine.arch.memory ∧
    (fullImageInternXorReturned queued profiles site auxiliary before).inputs = before.inputs := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageInternXorReturned,fullImageInternXorRetired,fullImageInternXorData,fullImageInternXorConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_intern_xor_returned_control (profiles : ExecutionData.Profiles)
    (queued : Bool) (site : Nat) (auxiliary : Bool) (before : InputControl.State Memory) :
    (fullImageInternXorReturned queued profiles site auxiliary before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageInternXorReturned queued profiles site auxiliary before).bus.machine.mode = .running ∧
    (fullImageInternXorReturned queued profiles site auxiliary before).previousReset = before.previousReset ∧
    (fullImageInternXorReturned queued profiles site auxiliary before).phase = before.phase ∧
    (fullImageInternXorReturned queued profiles site auxiliary before).bus.cycleActive = before.bus.cycleActive ∧
    (fullImageInternXorReturned queued profiles site auxiliary before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageInternXorReturned queued profiles site auxiliary before).bus.machine.locked = false ∧
    (fullImageInternXorReturned queued profiles site auxiliary before).bus.machine.pending.nmi = before.bus.machine.pending.nmi ∧
    (fullImageInternXorReturned queued profiles site auxiliary before).bus.machine.arch.flags.trap = before.bus.machine.arch.flags.trap := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageInternXorReturned,fullImageInternXorRetired,fullImageInternXorData,fullImageInternXorConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_intern_xor_returned_decision (profiles : ExecutionData.Profiles)
    (queued : Bool) (site : Nat) (auxiliary : Bool) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageInternXorReturned queued profiles site auxiliary before).bus.machine.arch.flags
      (fullImageInternXorReturned queued profiles site auxiliary before).bus.machine.pending
      (fullImageInternXorReturned queued profiles site auxiliary before).bus.machine.recognition
      (fullImageInternXorReturned queued profiles site auxiliary before).inputs.intr = .executeNext := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageInternXorReturned,fullImageInternXorRetired,fullImageInternXorData,fullImageInternXorConsumed,even,ite_true,Bool.false_eq_true,ite_false]
  all_goals
    cases sampling : profiles.trapSampling <;>
      simp [InputControl.afterInstruction,ExecutionPhases.retire,ExecutionPhases.begin,
        fullImageFreshTwoConsumed,fullImageFreshOddPairConsumed,fullImageGcPairConsumed,fullImageInternXorDecoded,
        Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.trapAt,
        Retirement.windowFor,ExecutionData.beginInstruction,fullImageInternXorArch,fullImageInternXorDataArch,SectorLisp.X86.setReg,ExecutionData.advance,
        ArithmeticBus.flagged,OperandBus.refresh,Arithmetic.aluFlags,Arithmetic.aluResult,Arithmetic.logicFlags,
        InterruptControl.chooseBoundary,SectorLisp.X86.setIp,sampling,noNmi,noIntr,noTrap]

theorem fullImage_intern_xor_returned_noGrant (profiles : ExecutionData.Profiles)
    (queued : Bool) (site : Nat) (auxiliary : Bool) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageInternXorReturned queued profiles site auxiliary before).bus
      (fullImageInternXorReturned queued profiles site auxiliary before).inputs.hold = none := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageInternXorReturned,fullImageInternXorRetired,fullImageInternXorData,fullImageInternXorConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;>
    simpa [BusControl.grantDecision,InputControl.afterInstruction,ExecutionPhases.retire,fullImageInternXorDecoded,
      Retirement.finishData,Retirement.needsQueueReset,ExecutionPhases.begin,ExecutionData.beginInstruction,
      fullImageFreshTwoConsumed,fullImageFreshOddPairConsumed,fullImageGcPairConsumed,unlocked] using noGrant

theorem fullImage_intern_xor_returned_ready (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat) (auxiliary : Bool)
    (before : InputControl.State Memory) (pre : FullImageNativeEventReady before before) :
    FullImageNativeEventReady before (fullImageInternXorReturned queued profiles site auxiliary before) := by
  obtain ⟨arch,prefetch,regs,segments,memory,ip,world,inputs⟩ := fullImage_intern_xor_returned_frame profiles queued site auxiliary before
  obtain ⟨owner,running,reset,phase,idle,ack,unlocked,nmi,trap⟩ := fullImage_intern_xor_returned_control profiles queued site auxiliary before
  exact ⟨world.trans memory.symm,inputs,owner.trans pre.owner,running,by rw [inputs];exact pre.noReset,reset.trans pre.previousReset,
    phase.trans pre.boundary,idle.trans pre.idle,ack.trans pre.acknowledge,unlocked,nmi.trans pre.noNmi,by rw [inputs];exact pre.noIntr,
    trap.trans pre.noTrap,fullImage_intern_xor_returned_noGrant profiles queued site auxiliary before pre.unlocked pre.noGrant,
    fullImage_intern_xor_returned_decision profiles queued site auxiliary before pre.noNmi pre.noIntr pre.noTrap⟩

/-- Actual word XOR DI,DI execution preserves full source/resources and actual
control while retaining exactly the RAM-derived prefetch state. -/
theorem fullImage_intern_xor_execution (queued : Bool) {site : Nat} {auxiliary : Bool}
    {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {limit reserve : Nat} {localEnvironment : Ptr} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (bytes : FullImageInternXorBytes before.bus.machine site)
    (fixed : before.bus.machine.arch.segments .cs=0x2000) (bound : site+2≤65536) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site)
    (queue : before.bus.machine.prefetch.bytes=if queued then [0x31] else [])
    (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued=true → site%2=1) (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final : InputControl.State Memory, ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch=SectorLisp.X86.RuntimeCore.execute auxiliary fullImageInternXorInstruction 2 before.bus.machine.arch ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      final.bus.machine.prefetch=(fullImageInternXorConsumed queued before.bus.machine site).prefetch ∧
      (∀ offset : Word, SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageNativeEventReady before final := by
  let final := fullImageInternXorReturned queued profiles site auxiliary before
  have run := fullImage_intern_xor_event_step (auxiliary := auxiliary) queued profiles haltProfile waitProfile bytes fixed bound queue next oddQueued ready.owner
    platform ready.world ready.running ready.noReset ready.previousReset ready.boundary ready.idle ready.acknowledge ready.decision
  have core := fullImage_intern_xor_returned_core queued profiles site auxiliary before bytes entry
  obtain ⟨arch,prefetch,regs,segments,memory,ip,world,inputs⟩ := fullImage_intern_xor_returned_frame profiles queued site auxiliary before
  have direction : final.bus.machine.arch.flags.direction=before.bus.machine.arch.flags.direction := by rw [arch];rfl
  have common := pre.readonly_register_frame memory segments
    (by rw [regs];rfl) (by rw [regs];rfl) (by rw [regs];rfl)
    (by rw [regs];rfl) (by rw [regs];rfl) direction
  have loaded : DataBytesLoaded image final.bus.machine.arch := by intro i byte member;rw [memory];exact data i byte member
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    unfold SectorLisp.X86.loadWord;rw [memory,segments]
  exact ⟨final,_,run,core,arch.trans (fullImage_intern_xor_arch _ _),common,loaded,prefetch,words,
    fullImage_intern_xor_returned_ready queued profiles site auxiliary before ready⟩

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullImage_intern_xor_returned_frame
#print axioms SlispCompiler.Correctness.fullImage_intern_xor_returned_control
#print axioms SlispCompiler.Correctness.fullImage_intern_xor_returned_decision
#print axioms SlispCompiler.Correctness.fullImage_intern_xor_returned_noGrant
#print axioms SlispCompiler.Correctness.fullImage_intern_xor_returned_ready
#print axioms SlispCompiler.Correctness.fullImage_intern_xor_execution
