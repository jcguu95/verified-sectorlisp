import SlispCompiler.Correctness.FullImageNativeXorAlCore
import SlispCompiler.Correctness.FullImageExecutionControlFrame

/- Actual XOR AL,7; retains the original independent logical auxiliary flag.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_native_xor_al_returned_frame (profiles : ExecutionData.Profiles)
    (queued : Bool) (site : Nat) (auxiliary : Bool) (before : InputControl.State Memory) :
    (fullImageNativeXorAlReturned queued profiles site auxiliary before).bus.machine.arch = fullImageNativeXorAlArch auxiliary before.bus.machine.arch ∧
    (fullImageNativeXorAlReturned queued profiles site auxiliary before).bus.machine.prefetch = (fullImageNativeXorAlConsumed queued before.bus.machine site).prefetch ∧
    (fullImageNativeXorAlReturned queued profiles site auxiliary before).bus.machine.arch.regs = (SectorLisp.X86.writeByteReg before.bus.machine.arch .al (SectorLisp.X86.readByteReg before.bus.machine.arch .al ^^^ 7)).regs ∧
    (fullImageNativeXorAlReturned queued profiles site auxiliary before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImageNativeXorAlReturned queued profiles site auxiliary before).bus.machine.arch.memory = before.bus.machine.arch.memory ∧
    (fullImageNativeXorAlReturned queued profiles site auxiliary before).bus.machine.arch.ip = before.bus.machine.arch.ip+2 ∧
    (fullImageNativeXorAlReturned queued profiles site auxiliary before).world = before.bus.machine.arch.memory ∧
    (fullImageNativeXorAlReturned queued profiles site auxiliary before).inputs = before.inputs := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageNativeXorAlReturned,fullImageNativeXorAlRetired,fullImageNativeXorAlData,fullImageNativeXorAlConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_native_xor_al_returned_control (profiles : ExecutionData.Profiles)
    (queued : Bool) (site : Nat) (auxiliary : Bool) (before : InputControl.State Memory) :
    (fullImageNativeXorAlReturned queued profiles site auxiliary before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageNativeXorAlReturned queued profiles site auxiliary before).bus.machine.mode = .running ∧
    (fullImageNativeXorAlReturned queued profiles site auxiliary before).previousReset = before.previousReset ∧
    (fullImageNativeXorAlReturned queued profiles site auxiliary before).phase = before.phase ∧
    (fullImageNativeXorAlReturned queued profiles site auxiliary before).bus.cycleActive = before.bus.cycleActive ∧
    (fullImageNativeXorAlReturned queued profiles site auxiliary before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageNativeXorAlReturned queued profiles site auxiliary before).bus.machine.locked = false ∧
    (fullImageNativeXorAlReturned queued profiles site auxiliary before).bus.machine.pending.nmi = before.bus.machine.pending.nmi ∧
    (fullImageNativeXorAlReturned queued profiles site auxiliary before).bus.machine.arch.flags.trap = before.bus.machine.arch.flags.trap := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageNativeXorAlReturned,fullImageNativeXorAlRetired,fullImageNativeXorAlData,fullImageNativeXorAlConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_native_xor_al_returned_decision (profiles : ExecutionData.Profiles)
    (queued : Bool) (site : Nat) (auxiliary : Bool) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageNativeXorAlReturned queued profiles site auxiliary before).bus.machine.arch.flags
      (fullImageNativeXorAlReturned queued profiles site auxiliary before).bus.machine.pending
      (fullImageNativeXorAlReturned queued profiles site auxiliary before).bus.machine.recognition
      (fullImageNativeXorAlReturned queued profiles site auxiliary before).inputs.intr = .executeNext := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageNativeXorAlReturned,fullImageNativeXorAlRetired,fullImageNativeXorAlData,fullImageNativeXorAlConsumed,even,ite_true,Bool.false_eq_true,ite_false]
  all_goals
    cases sampling : profiles.trapSampling <;>
      simp [InputControl.afterInstruction,ExecutionPhases.retire,ExecutionPhases.begin,
        fullImageFreshTwoConsumed,fullImageFreshTripleConsumed,fullImageFreshOddTripleConsumed,fullImageFreshOddPairConsumed,fullImageGcPairConsumed,Prefetch.consume,fullImageXorAlDecoded,
        Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.trapAt,
        Retirement.windowFor,ExecutionData.beginInstruction,fullImageNativeXorAlArch,fullImageXorAlArch,ExecutionData.advance,
        ArithmeticBus.flagged,OperandBus.refresh,Arithmetic.aluFlags,Arithmetic.logicFlags,Arithmetic.aluResult,SectorLisp.X86.writeByteReg,SectorLisp.X86.byteRegWord,
        InterruptControl.chooseBoundary,SectorLisp.X86.setIp,SectorLisp.X86.setReg,sampling,noNmi,noIntr,noTrap]

theorem fullImage_native_xor_al_returned_noGrant (profiles : ExecutionData.Profiles)
    (queued : Bool) (site : Nat) (auxiliary : Bool) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageNativeXorAlReturned queued profiles site auxiliary before).bus
      (fullImageNativeXorAlReturned queued profiles site auxiliary before).inputs.hold = none := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageNativeXorAlReturned,fullImageNativeXorAlRetired,fullImageNativeXorAlData,fullImageNativeXorAlConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;>
    simpa [BusControl.grantDecision,InputControl.afterInstruction,ExecutionPhases.retire,fullImageXorAlDecoded,
      Retirement.finishData,Retirement.needsQueueReset,ExecutionPhases.begin,ExecutionData.beginInstruction,
      fullImageFreshTwoConsumed,fullImageFreshTripleConsumed,fullImageFreshOddTripleConsumed,fullImageFreshOddPairConsumed,fullImageGcPairConsumed,Prefetch.consume,unlocked] using noGrant

theorem fullImage_native_xor_al_returned_ready (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat) (auxiliary : Bool)
    (before : InputControl.State Memory) (pre : FullImageNativeEventReady before before) :
    FullImageNativeEventReady before (fullImageNativeXorAlReturned queued profiles site auxiliary before) := by
  obtain ⟨arch,prefetch,regs,segments,memory,ip,world,inputs⟩ := fullImage_native_xor_al_returned_frame profiles queued site auxiliary before
  obtain ⟨owner,running,reset,phase,idle,ack,unlocked,nmi,trap⟩ := fullImage_native_xor_al_returned_control profiles queued site auxiliary before
  exact ⟨world.trans memory.symm,inputs,owner.trans pre.owner,running,by rw [inputs];exact pre.noReset,reset.trans pre.previousReset,
    phase.trans pre.boundary,idle.trans pre.idle,ack.trans pre.acknowledge,unlocked,nmi.trans pre.noNmi,by rw [inputs];exact pre.noIntr,
    trap.trans pre.noTrap,fullImage_native_xor_al_returned_noGrant profiles queued site auxiliary before pre.unlocked pre.noGrant,
    fullImage_native_xor_al_returned_decision profiles queued site auxiliary before pre.noNmi pre.noIntr pre.noTrap⟩

/-- Actual XOR AL,7 execution preserves full source/resources and actual
control while retaining exactly the RAM-derived prefetch state. -/
theorem fullImage_native_xor_al_execution (queued : Bool) {site : Nat} {auxiliary : Bool}
    {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {limit reserve : Nat} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (data : DataBytesLoaded image before.bus.machine.arch) (bytes : FullImageNativeXorAlBytes before.bus.machine site)
    (fixed : before.bus.machine.arch.segments .cs=0x2000) (bound : site+2≤65536) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site)
    (queue : before.bus.machine.prefetch.bytes=if queued then [0x34] else [])
    (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued=true → site%2=1) (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final : InputControl.State Memory, ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch=SectorLisp.X86.RuntimeCore.execute auxiliary fullImageXorAlInstruction 2 before.bus.machine.arch ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit reserve ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      final.bus.machine.prefetch=(fullImageNativeXorAlConsumed queued before.bus.machine site).prefetch ∧
      (∀ offset : Word, SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageNativeEventReady before final := by
  let final := fullImageNativeXorAlReturned queued profiles site auxiliary before
  have run := fullImage_native_xor_al_event_step (auxiliary := auxiliary) queued profiles haltProfile waitProfile bytes fixed bound queue next oddQueued ready.owner
    platform ready.world ready.running ready.noReset ready.previousReset ready.boundary ready.idle ready.acknowledge ready.decision
  have core := fullImage_native_xor_al_returned_core queued profiles site auxiliary before bytes entry
  obtain ⟨arch,prefetch,regs,segments,memory,ip,world,inputs⟩ := fullImage_native_xor_al_returned_frame profiles queued site auxiliary before
  have direction : final.bus.machine.arch.flags.direction=before.bus.machine.arch.flags.direction := by rw [arch];rfl
  have common := pre.readonly_register_frame memory segments (by rw [regs];rfl) (by rw [regs];rfl) (by rw [regs];rfl) (by rw [regs];rfl) direction
  have loaded : DataBytesLoaded image final.bus.machine.arch := by intro i byte member;rw [memory];exact data i byte member
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    unfold SectorLisp.X86.loadWord;rw [memory,segments]
  exact ⟨final,_,run,core,arch.trans (fullImage_native_xor_al_arch _ _),common,loaded,prefetch,words,
    fullImage_native_xor_al_returned_ready queued profiles site auxiliary before ready⟩

end SlispCompiler.Correctness
