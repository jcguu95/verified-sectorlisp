import SlispCompiler.Correctness.FullImageInternMovParse
import SlispCompiler.Correctness.FullImageNativeEventReady
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
/- Real fresh/queued MOV BP,DI retirement preserves actual RAM-derived queue and
all control needed for the following SUB. Aided by Muse Spark and Codex. -/
def fullImageInternMovData (queued : Bool) (site : Nat) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin {before.bus with machine:=fullImageInternMovConsumed queued before.bus.machine site}
    before.bus.machine.arch.memory []
def fullImageInternMovRetired (profiles : ExecutionData.Profiles) (queued : Bool) (site : Nat) (before : InputControl.State Memory) :=
  ExecutionPhases.retire profiles fullImageInternMovDecoded.instruction before.bus.machine
    (fullImageInternMovData queued site before) (fullImageInternMovArch before.bus.machine.arch)
def fullImageInternMovReturned (profiles : ExecutionData.Profiles) (queued : Bool) (site : Nat) (before : InputControl.State Memory) :=
  InputControl.afterInstruction before (fullImageInternMovRetired profiles queued site before) before.inputs

theorem fullImage_intern_mov_event_step
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory} {site : Nat} (queued : Bool)
    (bytes : FullImageInternMovBytes before.bus.machine site) (fixed : before.bus.machine.arch.segments .cs=0x2000)
    (bound : site+2≤65536) (queue : before.bus.machine.prefetch.bytes=if queued then [0x89] else [])
    (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued=true → site%2=1)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageNativeEventReady before before) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageInternMovEvents queued before.bus.machine site) [] [] before.inputs))
      (.ordinary (fullImageInternMovReturned profiles queued site before)) := by
  let parsed := fullImageInternMovParsed queued before.bus.machine site bytes fixed bound queue next oddQueued quiet.owner
  have dataArch : (fullImageInternMovData queued site before).bus.machine.arch=before.bus.machine.arch := by
    cases queued <;> by_cases even : site%2=0
    all_goals simp only [fullImageInternMovData,fullImageInternMovConsumed,Bool.false_eq_true,even,ite_true,ite_false] <;> rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs
      parsed.events [] [] (fullImageInternMovRetired profiles queued site before) before.inputs := by
    rw [platform,quiet.world]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs [] parsed quiet.idle quiet.acknowledge
      none [] (fullImageInternMovData queued site before) (fullImageInternMovArch before.bus.machine.arch) rfl
      (EpochInput.Steps.refl _ _ quiet.noReset) (by
        change ExecutionData.Action OperandBus.ramPlatform profiles none 2 fullImageInternMovDecoded.instruction
          (fullImageInternMovData queued site before).bus.machine.arch _ _ _ _
        rw [dataArch];exact fullImage_intern_mov_action profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := ⟨quiet.noReset,quiet.previousReset,by rw [quiet.running];decide⟩
  exact .ordinary _ _ _ (InputControl.Step.instruction before parsed.events [] []
    (fullImageInternMovRetired profiles queued site before) before.inputs canOperate quiet.boundary quiet.running quiet.decision epoch)

theorem fullImage_intern_mov_returned_frame (profiles : ExecutionData.Profiles) (queued : Bool) (site : Nat) (before : InputControl.State Memory) :
    (fullImageInternMovReturned profiles queued site before).bus.machine.arch=fullImageInternMovArch before.bus.machine.arch ∧
    (fullImageInternMovReturned profiles queued site before).bus.machine.prefetch=(fullImageInternMovConsumed queued before.bus.machine site).prefetch ∧
    (fullImageInternMovReturned profiles queued site before).bus.machine.arch.segments=before.bus.machine.arch.segments ∧
    (fullImageInternMovReturned profiles queued site before).bus.machine.arch.memory=before.bus.machine.arch.memory ∧
    (fullImageInternMovReturned profiles queued site before).bus.machine.arch.flags=before.bus.machine.arch.flags ∧
    (fullImageInternMovReturned profiles queued site before).bus.machine.arch.ip=before.bus.machine.arch.ip+2 ∧
    (fullImageInternMovReturned profiles queued site before).bus.machine.arch.regs .bp=before.bus.machine.arch.regs .di ∧
    (∀ reg,reg≠.bp → (fullImageInternMovReturned profiles queued site before).bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
    (fullImageInternMovReturned profiles queued site before).inputs=before.inputs ∧
    (fullImageInternMovReturned profiles queued site before).world=before.bus.machine.arch.memory := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageInternMovReturned,fullImageInternMovRetired,fullImageInternMovData,
    fullImageInternMovConsumed,Bool.false_eq_true,even,ite_true,ite_false]
  all_goals refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,rfl,rfl⟩
  all_goals intro reg apart;change (if reg=.bp then before.bus.machine.arch.regs .di else before.bus.machine.arch.regs reg)=before.bus.machine.arch.regs reg;exact ite_eq_right apart

theorem fullImage_intern_mov_returned_control (profiles : ExecutionData.Profiles) (queued : Bool) (site : Nat) (before : InputControl.State Memory) :
    (fullImageInternMovReturned profiles queued site before).bus.machine.busOwner=before.bus.machine.busOwner ∧
    (fullImageInternMovReturned profiles queued site before).bus.machine.mode=.running ∧
    (fullImageInternMovReturned profiles queued site before).previousReset=before.previousReset ∧
    (fullImageInternMovReturned profiles queued site before).phase=before.phase ∧
    (fullImageInternMovReturned profiles queued site before).bus.cycleActive=before.bus.cycleActive ∧
    (fullImageInternMovReturned profiles queued site before).bus.acknowledge=before.bus.acknowledge ∧
    (fullImageInternMovReturned profiles queued site before).bus.machine.locked=false ∧
    (fullImageInternMovReturned profiles queued site before).bus.machine.pending.nmi=before.bus.machine.pending.nmi := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageInternMovReturned,fullImageInternMovRetired,fullImageInternMovData,
    fullImageInternMovConsumed,Bool.false_eq_true,even,ite_true,ite_false] <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_intern_mov_returned_decision (profiles : ExecutionData.Profiles) (queued : Bool) (site : Nat) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi=false) (noIntr : before.inputs.intr=false) (noTrap : before.bus.machine.arch.flags.trap=false) :
    InterruptControl.chooseBoundary (fullImageInternMovReturned profiles queued site before).bus.machine.arch.flags
      (fullImageInternMovReturned profiles queued site before).bus.machine.pending
      (fullImageInternMovReturned profiles queued site before).bus.machine.recognition
      (fullImageInternMovReturned profiles queued site before).inputs.intr=.executeNext := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageInternMovReturned,fullImageInternMovRetired,fullImageInternMovData,
    fullImageInternMovConsumed,Bool.false_eq_true,even,ite_true,ite_false]
  all_goals cases sampling : profiles.trapSampling <;>
    simp [InputControl.afterInstruction,ExecutionPhases.retire,ExecutionPhases.begin,ExecutionData.beginInstruction,
      fullImageFreshTwoConsumed,fullImageFreshOddPairConsumed,fullImageGcPairConsumed,fullImageInternMovDecoded,fullImageInternMovArch,
      Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.trapAt,Retirement.windowFor,
      InterruptControl.chooseBoundary,SectorLisp.X86.execute,SectorLisp.X86.writeOperand,SectorLisp.X86.readOperand,
      SectorLisp.X86.setIp,SectorLisp.X86.setReg,sampling,noNmi,noIntr,noTrap]

theorem fullImage_intern_mov_returned_noGrant (profiles : ExecutionData.Profiles) (queued : Bool) (site : Nat) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked=false) (noGrant : BusControl.grantDecision before.bus before.inputs.hold=none) :
    BusControl.grantDecision (fullImageInternMovReturned profiles queued site before).bus
      (fullImageInternMovReturned profiles queued site before).inputs.hold=none := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageInternMovReturned,fullImageInternMovRetired,fullImageInternMovData,
    fullImageInternMovConsumed,Bool.false_eq_true,even,ite_true,ite_false]
  all_goals simpa [BusControl.grantDecision,InputControl.afterInstruction,ExecutionPhases.retire,ExecutionPhases.begin,
    ExecutionData.beginInstruction,fullImageFreshTwoConsumed,fullImageFreshOddPairConsumed,fullImageGcPairConsumed,fullImageInternMovDecoded,
    Retirement.finishData,Retirement.needsQueueReset,unlocked] using noGrant

theorem fullImage_intern_mov_returned_ready (profiles : ExecutionData.Profiles) (queued : Bool) (site : Nat) (before : InputControl.State Memory)
    (pre : FullImageNativeEventReady before before) : FullImageNativeEventReady before (fullImageInternMovReturned profiles queued site before) := by
  obtain ⟨_,_,_,memory,flags,_,_,_,inputs,world⟩ := fullImage_intern_mov_returned_frame profiles queued site before
  obtain ⟨owner,running,reset,phase,idle,ack,unlocked,nmi⟩ := fullImage_intern_mov_returned_control profiles queued site before
  exact ⟨world.trans memory.symm,inputs,owner.trans pre.owner,running,by rw [inputs];exact pre.noReset,reset.trans pre.previousReset,
    phase.trans pre.boundary,idle.trans pre.idle,ack.trans pre.acknowledge,unlocked,nmi.trans pre.noNmi,by rw [inputs];exact pre.noIntr,
    (congrArg (fun f : Flags => f.trap) flags).trans pre.noTrap,
    fullImage_intern_mov_returned_noGrant profiles queued site before pre.unlocked pre.noGrant,
    fullImage_intern_mov_returned_decision profiles queued site before pre.noNmi pre.noIntr pre.noTrap⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_intern_mov_event_step
#print axioms SlispCompiler.Correctness.fullImage_intern_mov_returned_frame
#print axioms SlispCompiler.Correctness.fullImage_intern_mov_returned_control
#print axioms SlispCompiler.Correctness.fullImage_intern_mov_returned_decision
#print axioms SlispCompiler.Correctness.fullImage_intern_mov_returned_noGrant
#print axioms SlispCompiler.Correctness.fullImage_intern_mov_returned_ready
