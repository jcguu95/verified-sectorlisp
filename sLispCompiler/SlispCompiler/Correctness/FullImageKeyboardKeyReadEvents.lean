import SlispCompiler.Correctness.FullImageKeyboardKeyReadRam
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
/- Actual two-byte private key MOV with data RAM epoch and retirement.
Aided by Muse Spark and Codex. -/
def fullImageKeyboardKeyReadData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin {before.bus with machine:=fullImageFreshTwoConsumed before.bus.machine 8} before.bus.machine.arch.memory []
def fullImageKeyboardKeyReadRetired (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImageKeyboardKeyReadDecoded.instruction before.bus.machine
    (fullImageKeyboardKeyReadData before) (fullImageKeyboardKeyReadArch before.bus.machine.arch)
def fullImageKeyboardKeyReadReturned (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageKeyboardKeyReadRetired profiles before) before.inputs

theorem fullImage_keyboard_key_read_event_step {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (loaded : FullImageKeyboardQueueCodeLoaded before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs=fullImageKeyboardQueueSegment)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before)
    (next : before.bus.machine.prefetch.nextOffset=8) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageFreshTwoEvents true before.bus.machine 8)
        (fullImageGcReadEpochEvents (fullImageKeyboardKeyReadBeats before.bus.machine.arch))
        (fullImageKeyboardKeyReadBeats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImageKeyboardKeyReadReturned profiles before)) := by
  let parsed : ExecutionData.Parsed OperandBus.ramPlatform before.bus.machine
      (fullImageFreshTwoConsumed before.bus.machine 8) before.bus.machine.arch.memory before.bus.machine.arch.memory := {
    events:=fullImageFreshTwoEvents true before.bus.machine 8,bytes:=[0x8b,0x05],decoded:=fullImageKeyboardKeyReadDecoded,
    actualParse:=rfl,exhausted:=rfl,read:=fullImage_keyboard_key_read_read before.bus.machine loaded cs quiet.queue next quiet.owner }
  have grant : BusControl.grantDecision (fullImageKeyboardKeyReadData before).bus before.inputs.hold=none := by
    simpa [fullImageKeyboardKeyReadData,ExecutionPhases.begin,ExecutionData.beginInstruction,ExecutionData.hasLock,
      fullImageFreshTwoConsumed,BusControl.grantDecision] using quiet.noGrant
  have history : EpochInput.Steps OperandBus.ramPlatform (fullImageKeyboardKeyReadData before) before.inputs
      (fullImageGcReadEpochEvents (fullImageKeyboardKeyReadBeats before.bus.machine.arch))
      (fullImageKeyboardKeyReadBeats before.bus.machine.arch) (fullImageKeyboardKeyReadData before) before.inputs := by
    exact fullImageRam_read_epoch (before:=fullImageKeyboardKeyReadData before) (fullImageKeyboardKeyReadAddress before.bus.machine.arch)
      rfl quiet.noReset quiet.owner quiet.idle grant rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents (fullImageKeyboardKeyReadBeats before.bus.machine.arch)) (fullImageKeyboardKeyReadBeats before.bus.machine.arch)
      (fullImageKeyboardKeyReadRetired profiles before) before.inputs := by
    rw [platform,quiet.world]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _ parsed quiet.idle quiet.acknowledge none _
      (fullImageKeyboardKeyReadData before) (fullImageKeyboardKeyReadArch before.bus.machine.arch) rfl history
      (fullImage_keyboard_key_read_action profiles before.bus.machine.arch)
  have operate : InputControl.CanOperate before := ⟨quiet.noReset,quiet.previousReset,by rw [quiet.running];decide⟩
  exact .ordinary _ _ _ (InputControl.Step.instruction before parsed.events _ _ (fullImageKeyboardKeyReadRetired profiles before)
    before.inputs operate quiet.boundary quiet.running quiet.decision epoch)

theorem fullImage_keyboard_key_read_returned_frame (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImageKeyboardKeyReadReturned profiles before).bus.machine.arch=fullImageKeyboardKeyReadArch before.bus.machine.arch ∧
    (fullImageKeyboardKeyReadReturned profiles before).bus.machine.prefetch.bytes=[] ∧
    (fullImageKeyboardKeyReadReturned profiles before).bus.machine.prefetch.nextOffset=10 ∧
    (fullImageKeyboardKeyReadReturned profiles before).bus.machine.arch.regs .ax=fullImageKeyboardKeyReadValue before.bus.machine.arch ∧
    (∀ reg,reg≠.ax → (fullImageKeyboardKeyReadReturned profiles before).bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
    (fullImageKeyboardKeyReadReturned profiles before).bus.machine.arch.segments=before.bus.machine.arch.segments ∧
    (fullImageKeyboardKeyReadReturned profiles before).bus.machine.arch.memory=before.bus.machine.arch.memory ∧
    (fullImageKeyboardKeyReadReturned profiles before).bus.machine.arch.flags=before.bus.machine.arch.flags ∧
    (fullImageKeyboardKeyReadReturned profiles before).bus.machine.arch.ip=before.bus.machine.arch.ip+2 := by
  refine ⟨rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,rfl⟩
  intro reg apart
  change (if reg=.ax then _ else before.bus.machine.arch.regs reg)=_
  rw [ite_eq_right apart]
theorem fullImage_keyboard_key_read_returned_control (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) :
    (fullImageKeyboardKeyReadReturned profiles before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageKeyboardKeyReadReturned profiles before).bus.machine.mode = .running ∧
    (fullImageKeyboardKeyReadReturned profiles before).previousReset = before.previousReset ∧
    (fullImageKeyboardKeyReadReturned profiles before).phase = before.phase ∧
    (fullImageKeyboardKeyReadReturned profiles before).bus.cycleActive = before.bus.cycleActive ∧
    (fullImageKeyboardKeyReadReturned profiles before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageKeyboardKeyReadReturned profiles before).bus.machine.locked = false ∧
    (fullImageKeyboardKeyReadReturned profiles before).bus.machine.pending.nmi = before.bus.machine.pending.nmi ∧
    (fullImageKeyboardKeyReadReturned profiles before).bus.machine.arch.flags.trap = before.bus.machine.arch.flags.trap := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_keyboard_key_read_returned_decision (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageKeyboardKeyReadReturned profiles before).bus.machine.arch.flags
      (fullImageKeyboardKeyReadReturned profiles before).bus.machine.pending
      (fullImageKeyboardKeyReadReturned profiles before).bus.machine.recognition
      (fullImageKeyboardKeyReadReturned profiles before).inputs.intr = .executeNext := by
    cases sampling : profiles.trapSampling <;>
      simp [fullImageKeyboardKeyReadReturned,fullImageKeyboardKeyReadRetired,fullImageKeyboardKeyReadData,InputControl.afterInstruction,ExecutionPhases.retire,ExecutionPhases.begin,
        fullImageFreshTwoConsumed,fullImageKeyboardKeyReadDecoded,
        Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.trapAt,
        Retirement.windowFor,ExecutionData.beginInstruction,fullImageKeyboardKeyReadArch,SectorLisp.X86.setReg,ExecutionData.advance,

        InterruptControl.chooseBoundary,SectorLisp.X86.setIp,sampling,noNmi,noIntr,noTrap]

theorem fullImage_keyboard_key_read_returned_noGrant (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageKeyboardKeyReadReturned profiles before).bus
      (fullImageKeyboardKeyReadReturned profiles before).inputs.hold = none := by
    simpa [fullImageKeyboardKeyReadReturned,fullImageKeyboardKeyReadRetired,fullImageKeyboardKeyReadData,BusControl.grantDecision,InputControl.afterInstruction,ExecutionPhases.retire,fullImageKeyboardKeyReadDecoded,
      Retirement.finishData,Retirement.needsQueueReset,ExecutionPhases.begin,ExecutionData.beginInstruction,
      fullImageFreshTwoConsumed,unlocked] using noGrant

theorem fullImage_keyboard_key_read_returned_ready (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) (pre : FullImageNativeEventReady before before) :
    FullImageNativeEventReady before (fullImageKeyboardKeyReadReturned profiles before) := by
  obtain ⟨owner,running,reset,phase,idle,ack,unlocked,nmi,trap⟩ := fullImage_keyboard_key_read_returned_control profiles before
  exact ⟨rfl,rfl,owner.trans pre.owner,running,pre.noReset,reset.trans pre.previousReset,
    phase.trans pre.boundary,idle.trans pre.idle,ack.trans pre.acknowledge,unlocked,nmi.trans pre.noNmi,pre.noIntr,
    trap.trans pre.noTrap,fullImage_keyboard_key_read_returned_noGrant profiles before pre.unlocked pre.noGrant,
    fullImage_keyboard_key_read_returned_decision profiles before pre.noNmi pre.noIntr pre.noTrap⟩

end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_keyboard_key_read_event_step
#print axioms SlispCompiler.Correctness.fullImage_keyboard_key_read_returned_frame
#print axioms SlispCompiler.Correctness.fullImage_keyboard_key_read_returned_control
#print axioms SlispCompiler.Correctness.fullImage_keyboard_key_read_returned_decision
#print axioms SlispCompiler.Correctness.fullImage_keyboard_key_read_returned_noGrant
#print axioms SlispCompiler.Correctness.fullImage_keyboard_key_read_returned_ready
