import SlispCompiler.Correctness.FullImageKeyboardCursorRam
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
/- Actual four-byte private cursor MOV with data RAM epoch and retirement.
Aided by Muse Spark and Codex. -/
def fullImageKeyboardCursorData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin {before.bus with machine:=fullImageFreshFourEvenConsumed before.bus.machine 4} before.bus.machine.arch.memory []
def fullImageKeyboardCursorRetired (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImageKeyboardCursorDecoded.instruction before.bus.machine
    (fullImageKeyboardCursorData before) (fullImageKeyboardCursorArch before.bus.machine.arch)
def fullImageKeyboardCursorReturned (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageKeyboardCursorRetired profiles before) before.inputs

theorem fullImage_keyboard_cursor_event_step {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (loaded : FullImageKeyboardQueueCodeLoaded before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs=fullImageKeyboardQueueSegment)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before)
    (next : before.bus.machine.prefetch.nextOffset=4) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageFreshFourEvenEvents before.bus.machine 4)
        (fullImageGcReadEpochEvents (fullImageKeyboardCursorBeats before.bus.machine.arch))
        (fullImageKeyboardCursorBeats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImageKeyboardCursorReturned profiles before)) := by
  let parsed : ExecutionData.Parsed OperandBus.ramPlatform before.bus.machine
      (fullImageFreshFourEvenConsumed before.bus.machine 4) before.bus.machine.arch.memory before.bus.machine.arch.memory := {
    events:=fullImageFreshFourEvenEvents before.bus.machine 4,bytes:=[0x8b,0x3e,0,1],decoded:=fullImageKeyboardCursorDecoded,
    actualParse:=rfl,exhausted:=rfl,read:=fullImage_keyboard_cursor_read before.bus.machine loaded cs quiet.queue next quiet.owner }
  have grant : BusControl.grantDecision (fullImageKeyboardCursorData before).bus before.inputs.hold=none := by
    simpa [fullImageKeyboardCursorData,ExecutionPhases.begin,ExecutionData.beginInstruction,ExecutionData.hasLock,
      fullImageFreshFourEvenConsumed,BusControl.grantDecision] using quiet.noGrant
  have history : EpochInput.Steps OperandBus.ramPlatform (fullImageKeyboardCursorData before) before.inputs
      (fullImageGcReadEpochEvents (fullImageKeyboardCursorBeats before.bus.machine.arch))
      (fullImageKeyboardCursorBeats before.bus.machine.arch) (fullImageKeyboardCursorData before) before.inputs := by
    exact fullImageRam_read_epoch (before:=fullImageKeyboardCursorData before) (fullImageKeyboardCursorAddress before.bus.machine.arch)
      rfl quiet.noReset quiet.owner quiet.idle grant rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents (fullImageKeyboardCursorBeats before.bus.machine.arch)) (fullImageKeyboardCursorBeats before.bus.machine.arch)
      (fullImageKeyboardCursorRetired profiles before) before.inputs := by
    rw [platform,quiet.world]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _ parsed quiet.idle quiet.acknowledge none _
      (fullImageKeyboardCursorData before) (fullImageKeyboardCursorArch before.bus.machine.arch) rfl history
      (fullImage_keyboard_cursor_action profiles before.bus.machine.arch)
  have operate : InputControl.CanOperate before := ⟨quiet.noReset,quiet.previousReset,by rw [quiet.running];decide⟩
  exact .ordinary _ _ _ (InputControl.Step.instruction before parsed.events _ _ (fullImageKeyboardCursorRetired profiles before)
    before.inputs operate quiet.boundary quiet.running quiet.decision epoch)

theorem fullImage_keyboard_cursor_returned_frame (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImageKeyboardCursorReturned profiles before).bus.machine.arch=fullImageKeyboardCursorArch before.bus.machine.arch ∧
    (fullImageKeyboardCursorReturned profiles before).bus.machine.prefetch.bytes=[] ∧
    (fullImageKeyboardCursorReturned profiles before).bus.machine.prefetch.nextOffset=8 ∧
    (fullImageKeyboardCursorReturned profiles before).bus.machine.arch.regs .di=fullImageKeyboardCursorValue before.bus.machine.arch ∧
    (∀ reg,reg≠.di → (fullImageKeyboardCursorReturned profiles before).bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
    (fullImageKeyboardCursorReturned profiles before).bus.machine.arch.segments=before.bus.machine.arch.segments ∧
    (fullImageKeyboardCursorReturned profiles before).bus.machine.arch.memory=before.bus.machine.arch.memory ∧
    (fullImageKeyboardCursorReturned profiles before).bus.machine.arch.flags=before.bus.machine.arch.flags ∧
    (fullImageKeyboardCursorReturned profiles before).bus.machine.arch.ip=before.bus.machine.arch.ip+4 := by
  refine ⟨rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,rfl⟩
  intro reg apart
  change (if reg=.di then _ else before.bus.machine.arch.regs reg)=_
  rw [ite_eq_right apart]
theorem fullImage_keyboard_cursor_returned_control (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) :
    (fullImageKeyboardCursorReturned profiles before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageKeyboardCursorReturned profiles before).bus.machine.mode = .running ∧
    (fullImageKeyboardCursorReturned profiles before).previousReset = before.previousReset ∧
    (fullImageKeyboardCursorReturned profiles before).phase = before.phase ∧
    (fullImageKeyboardCursorReturned profiles before).bus.cycleActive = before.bus.cycleActive ∧
    (fullImageKeyboardCursorReturned profiles before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageKeyboardCursorReturned profiles before).bus.machine.locked = false ∧
    (fullImageKeyboardCursorReturned profiles before).bus.machine.pending.nmi = before.bus.machine.pending.nmi ∧
    (fullImageKeyboardCursorReturned profiles before).bus.machine.arch.flags.trap = before.bus.machine.arch.flags.trap := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_keyboard_cursor_returned_decision (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageKeyboardCursorReturned profiles before).bus.machine.arch.flags
      (fullImageKeyboardCursorReturned profiles before).bus.machine.pending
      (fullImageKeyboardCursorReturned profiles before).bus.machine.recognition
      (fullImageKeyboardCursorReturned profiles before).inputs.intr = .executeNext := by
    cases sampling : profiles.trapSampling <;>
      simp [fullImageKeyboardCursorReturned,fullImageKeyboardCursorRetired,fullImageKeyboardCursorData,InputControl.afterInstruction,ExecutionPhases.retire,ExecutionPhases.begin,
        fullImageFreshFourEvenConsumed,fullImageKeyboardCursorDecoded,
        Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.trapAt,
        Retirement.windowFor,ExecutionData.beginInstruction,fullImageKeyboardCursorArch,SectorLisp.X86.setReg,ExecutionData.advance,

        InterruptControl.chooseBoundary,SectorLisp.X86.setIp,sampling,noNmi,noIntr,noTrap]

theorem fullImage_keyboard_cursor_returned_noGrant (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageKeyboardCursorReturned profiles before).bus
      (fullImageKeyboardCursorReturned profiles before).inputs.hold = none := by
    simpa [fullImageKeyboardCursorReturned,fullImageKeyboardCursorRetired,fullImageKeyboardCursorData,BusControl.grantDecision,InputControl.afterInstruction,ExecutionPhases.retire,fullImageKeyboardCursorDecoded,
      Retirement.finishData,Retirement.needsQueueReset,ExecutionPhases.begin,ExecutionData.beginInstruction,
      fullImageFreshFourEvenConsumed,fullImageFreshFourOddConsumed,unlocked] using noGrant

theorem fullImage_keyboard_cursor_returned_ready (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) (pre : FullImageNativeEventReady before before) :
    FullImageNativeEventReady before (fullImageKeyboardCursorReturned profiles before) := by
  obtain ⟨owner,running,reset,phase,idle,ack,unlocked,nmi,trap⟩ := fullImage_keyboard_cursor_returned_control profiles before
  exact ⟨rfl,rfl,owner.trans pre.owner,running,pre.noReset,reset.trans pre.previousReset,
    phase.trans pre.boundary,idle.trans pre.idle,ack.trans pre.acknowledge,unlocked,nmi.trans pre.noNmi,pre.noIntr,
    trap.trans pre.noTrap,fullImage_keyboard_cursor_returned_noGrant profiles before pre.unlocked pre.noGrant,
    fullImage_keyboard_cursor_returned_decision profiles before pre.noNmi pre.noIntr pre.noTrap⟩

end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_keyboard_cursor_event_step
#print axioms SlispCompiler.Correctness.fullImage_keyboard_cursor_returned_frame
#print axioms SlispCompiler.Correctness.fullImage_keyboard_cursor_returned_control
#print axioms SlispCompiler.Correctness.fullImage_keyboard_cursor_returned_decision
#print axioms SlispCompiler.Correctness.fullImage_keyboard_cursor_returned_noGrant
#print axioms SlispCompiler.Correctness.fullImage_keyboard_cursor_returned_ready
