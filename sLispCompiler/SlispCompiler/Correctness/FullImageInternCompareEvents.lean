import SlispCompiler.Correctness.FullImageInternCompareAction
import SlispCompiler.Correctness.FullImageNativeEventReady
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 2000000
/- Actual CMP [DI],BH RAM fetch, one real RAM read cycle, arithmetic flags
and retirement. Aided by Muse Spark and Codex. -/
def fullImageInternCompareData (queued : Bool) (site : Nat) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin {before.bus with machine:=fullImageInternCompareConsumed queued before.bus.machine site}
    before.bus.machine.arch.memory []
def fullImageInternCompareRetired (profiles : ExecutionData.Profiles) (queued : Bool) (site : Nat) (before : InputControl.State Memory) :=
  ExecutionPhases.retire profiles fullImageInternCompareDecoded.instruction before.bus.machine
    (fullImageInternCompareData queued site before) (fullImageInternCompareArch before.bus.machine.arch)
def fullImageInternCompareReturned (profiles : ExecutionData.Profiles) (queued : Bool) (site : Nat) (before : InputControl.State Memory) :=
  InputControl.afterInstruction before (fullImageInternCompareRetired profiles queued site before) before.inputs

theorem fullImage_intern_compare_event_step (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory} {site : Nat} (queued : Bool)
    (bytes : FullImageInternCompareBytes before.bus.machine site) (fixed : before.bus.machine.arch.segments .cs=0x2000)
    (bound : site+2≤65536) (queue : before.bus.machine.prefetch.bytes=if queued then [0x38] else [])
    (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued=true → site%2=1)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageInternCompareEvents queued before.bus.machine site)
        (fullImageGcReadEpochEvents [fullImageInternCompareBeat before.bus.machine.arch])
        [fullImageInternCompareBeat before.bus.machine.arch] before.inputs))
      (.ordinary (fullImageInternCompareReturned profiles queued site before)) := by
  let parsed := fullImageInternCompareParsed queued before.bus.machine site bytes fixed bound queue next oddQueued ready.owner
  have dataArch : (fullImageInternCompareData queued site before).bus.machine.arch=before.bus.machine.arch := by
    cases queued <;> by_cases even : site%2=0
    all_goals simp only [fullImageInternCompareData,fullImageInternCompareConsumed,Bool.false_eq_true,even,ite_true,ite_false] <;> rfl
  have grant : BusControl.grantDecision (fullImageInternCompareData queued site before).bus before.inputs.hold=none := by
    cases queued <;> by_cases even : site%2=0
    all_goals simp only [fullImageInternCompareData,fullImageInternCompareConsumed,Bool.false_eq_true,even,ite_true,ite_false]
    all_goals simpa [ExecutionPhases.begin,ExecutionData.beginInstruction,ExecutionData.hasLock,
      fullImageFreshTwoConsumed,fullImageFreshOddPairConsumed,fullImageGcPairConsumed,BusControl.grantDecision] using ready.noGrant
  have history : EpochInput.Steps OperandBus.ramPlatform (fullImageInternCompareData queued site before) before.inputs
      (fullImageGcReadEpochEvents [fullImageInternCompareBeat before.bus.machine.arch])
      [fullImageInternCompareBeat before.bus.machine.arch] (fullImageInternCompareData queued site before) before.inputs := by
    apply fullImageGcReadBeat_epoch rfl ready.noReset
    · cases queued <;> by_cases even : site%2=0
      all_goals simpa [fullImageInternCompareData,fullImageInternCompareConsumed,Bool.false_eq_true,even,
        ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageFreshTwoConsumed,fullImageFreshOddPairConsumed,fullImageGcPairConsumed] using ready.owner
    · exact ready.idle
    · exact grant
    · exact dataArch.symm ▸ rfl
    · exact BusAccess.RamStep.readByte _ _
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs
      parsed.events (fullImageGcReadEpochEvents [fullImageInternCompareBeat before.bus.machine.arch])
      [fullImageInternCompareBeat before.bus.machine.arch] (fullImageInternCompareRetired profiles queued site before) before.inputs := by
    rw [platform,ready.world]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _ parsed ready.idle ready.acknowledge
      none _ (fullImageInternCompareData queued site before) (fullImageInternCompareArch before.bus.machine.arch) rfl history (by
        change ExecutionData.Action OperandBus.ramPlatform profiles none 2 fullImageInternCompareDecoded.instruction
          (fullImageInternCompareData queued site before).bus.machine.arch _ _ _ _
        rw [dataArch];exact fullImage_intern_compare_action profiles before.bus.machine.arch)
  have operate : InputControl.CanOperate before := ⟨ready.noReset,ready.previousReset,by rw [ready.running];decide⟩
  exact .ordinary _ _ _ (InputControl.Step.instruction before parsed.events _ _
    (fullImageInternCompareRetired profiles queued site before) before.inputs operate ready.boundary ready.running ready.decision epoch)

theorem fullImage_intern_compare_returned_frame (profiles : ExecutionData.Profiles)
    (queued : Bool) (site : Nat) (before : InputControl.State Memory) :
    (fullImageInternCompareReturned profiles queued site before).bus.machine.arch = fullImageInternCompareArch before.bus.machine.arch ∧
    (fullImageInternCompareReturned profiles queued site before).bus.machine.prefetch = (fullImageInternCompareConsumed queued before.bus.machine site).prefetch ∧
    (fullImageInternCompareReturned profiles queued site before).bus.machine.arch.regs = before.bus.machine.arch.regs ∧
    (fullImageInternCompareReturned profiles queued site before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImageInternCompareReturned profiles queued site before).bus.machine.arch.memory = before.bus.machine.arch.memory ∧
    (fullImageInternCompareReturned profiles queued site before).bus.machine.arch.ip = before.bus.machine.arch.ip+2 ∧
    (fullImageInternCompareReturned profiles queued site before).world = before.bus.machine.arch.memory ∧
    (fullImageInternCompareReturned profiles queued site before).inputs = before.inputs := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageInternCompareReturned,fullImageInternCompareRetired,fullImageInternCompareData,fullImageInternCompareConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_intern_compare_returned_control (profiles : ExecutionData.Profiles)
    (queued : Bool) (site : Nat) (before : InputControl.State Memory) :
    (fullImageInternCompareReturned profiles queued site before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageInternCompareReturned profiles queued site before).bus.machine.mode = .running ∧
    (fullImageInternCompareReturned profiles queued site before).previousReset = before.previousReset ∧
    (fullImageInternCompareReturned profiles queued site before).phase = before.phase ∧
    (fullImageInternCompareReturned profiles queued site before).bus.cycleActive = before.bus.cycleActive ∧
    (fullImageInternCompareReturned profiles queued site before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageInternCompareReturned profiles queued site before).bus.machine.locked = false ∧
    (fullImageInternCompareReturned profiles queued site before).bus.machine.pending.nmi = before.bus.machine.pending.nmi ∧
    (fullImageInternCompareReturned profiles queued site before).bus.machine.arch.flags.trap = before.bus.machine.arch.flags.trap := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageInternCompareReturned,fullImageInternCompareRetired,fullImageInternCompareData,fullImageInternCompareConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_intern_compare_returned_decision (profiles : ExecutionData.Profiles)
    (queued : Bool) (site : Nat) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageInternCompareReturned profiles queued site before).bus.machine.arch.flags
      (fullImageInternCompareReturned profiles queued site before).bus.machine.pending
      (fullImageInternCompareReturned profiles queued site before).bus.machine.recognition
      (fullImageInternCompareReturned profiles queued site before).inputs.intr = .executeNext := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageInternCompareReturned,fullImageInternCompareRetired,fullImageInternCompareData,fullImageInternCompareConsumed,even,ite_true,Bool.false_eq_true,ite_false]
  all_goals
    cases sampling : profiles.trapSampling <;>
      simp [InputControl.afterInstruction,ExecutionPhases.retire,ExecutionPhases.begin,
        fullImageFreshTwoConsumed,fullImageFreshOddPairConsumed,fullImageGcPairConsumed,fullImageInternCompareDecoded,
        Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.trapAt,
        Retirement.windowFor,ExecutionData.beginInstruction,fullImageInternCompareArch,ExecutionData.advance,
        ArithmeticBus.flagged,OperandBus.refresh,Arithmetic.aluFlags,Arithmetic.carryFlags,
        InterruptControl.chooseBoundary,SectorLisp.X86.setIp,sampling,noNmi,noIntr,noTrap]

theorem fullImage_intern_compare_returned_noGrant (profiles : ExecutionData.Profiles)
    (queued : Bool) (site : Nat) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageInternCompareReturned profiles queued site before).bus
      (fullImageInternCompareReturned profiles queued site before).inputs.hold = none := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageInternCompareReturned,fullImageInternCompareRetired,fullImageInternCompareData,fullImageInternCompareConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;>
    simpa [BusControl.grantDecision,InputControl.afterInstruction,ExecutionPhases.retire,fullImageInternCompareDecoded,
      Retirement.finishData,Retirement.needsQueueReset,ExecutionPhases.begin,ExecutionData.beginInstruction,
      fullImageFreshTwoConsumed,fullImageFreshOddPairConsumed,fullImageGcPairConsumed,unlocked] using noGrant

theorem fullImage_intern_compare_returned_ready (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat)
    (before : InputControl.State Memory) (pre : FullImageNativeEventReady before before) :
    FullImageNativeEventReady before (fullImageInternCompareReturned profiles queued site before) := by
  obtain ⟨arch,prefetch,regs,segments,memory,ip,world,inputs⟩ := fullImage_intern_compare_returned_frame profiles queued site before
  obtain ⟨owner,running,reset,phase,idle,ack,unlocked,nmi,trap⟩ := fullImage_intern_compare_returned_control profiles queued site before
  exact ⟨world.trans memory.symm,inputs,owner.trans pre.owner,running,by rw [inputs];exact pre.noReset,reset.trans pre.previousReset,
    phase.trans pre.boundary,idle.trans pre.idle,ack.trans pre.acknowledge,unlocked,nmi.trans pre.noNmi,by rw [inputs];exact pre.noIntr,
    trap.trans pre.noTrap,fullImage_intern_compare_returned_noGrant profiles queued site before pre.unlocked pre.noGrant,
    fullImage_intern_compare_returned_decision profiles queued site before pre.noNmi pre.noIntr pre.noTrap⟩

end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_intern_compare_event_step
#print axioms SlispCompiler.Correctness.fullImage_intern_compare_returned_frame
#print axioms SlispCompiler.Correctness.fullImage_intern_compare_returned_control
#print axioms SlispCompiler.Correctness.fullImage_intern_compare_returned_decision
#print axioms SlispCompiler.Correctness.fullImage_intern_compare_returned_noGrant
#print axioms SlispCompiler.Correctness.fullImage_intern_compare_returned_ready
