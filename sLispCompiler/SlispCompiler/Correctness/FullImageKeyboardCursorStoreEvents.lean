import SlispCompiler.Correctness.FullImageKeyboardCursorStoreRam
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
/- Actual four-byte private cursor write MOV with data RAM epoch and retirement.
Aided by Muse Spark and Codex. -/
def fullImageKeyboardCursorStoreData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin {before.bus with machine:=fullImageFreshFourEvenConsumed before.bus.machine 12} before.bus.machine.arch.memory []
def fullImageKeyboardCursorStoreWritten (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ⟨.data,ExecutionPhases.refreshed OperandBus.ramPlatform (fullImageKeyboardCursorStoreData before).bus
    (fullImageKeyboardCursorStoreWorld before.bus.machine.arch),fullImageKeyboardCursorStoreWorld before.bus.machine.arch⟩
def fullImageKeyboardCursorStoreRetired (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImageKeyboardCursorStoreDecoded.instruction before.bus.machine
    (fullImageKeyboardCursorStoreWritten before) (fullImageKeyboardCursorStoreArch before.bus.machine.arch)
def fullImageKeyboardCursorStoreReturned (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageKeyboardCursorStoreRetired profiles before) before.inputs

theorem fullImage_keyboard_cursor_store_event_step {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (loaded : FullImageKeyboardQueueCodeLoaded before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs=fullImageKeyboardQueueSegment)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before)
    (next : before.bus.machine.prefetch.nextOffset=12) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageFreshFourEvenEvents before.bus.machine 12)
        (fullImageGcReadEpochEvents (fullImageKeyboardCursorStoreBeats before.bus.machine.arch))
        (fullImageKeyboardCursorStoreBeats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImageKeyboardCursorStoreReturned profiles before)) := by
  let parsed : ExecutionData.Parsed OperandBus.ramPlatform before.bus.machine
      (fullImageFreshFourEvenConsumed before.bus.machine 12) before.bus.machine.arch.memory before.bus.machine.arch.memory := {
    events:=fullImageFreshFourEvenEvents before.bus.machine 12,bytes:=[0x89,0x3e,0,1],decoded:=fullImageKeyboardCursorStoreDecoded,
    actualParse:=rfl,exhausted:=rfl,read:=fullImage_keyboard_cursor_store_read before.bus.machine loaded cs quiet.queue next quiet.owner }
  have grant : BusControl.grantDecision (fullImageKeyboardCursorStoreData before).bus before.inputs.hold=none := by
    simpa [fullImageKeyboardCursorStoreData,ExecutionPhases.begin,ExecutionData.beginInstruction,ExecutionData.hasLock,
      fullImageFreshFourEvenConsumed,BusControl.grantDecision] using quiet.noGrant
  have history := fullImageRam_write_epoch (before:=fullImageKeyboardCursorStoreData before)
    (fullImageKeyboardCursorStoreAddress before.bus.machine.arch) (before.bus.machine.arch.regs .di)
    rfl quiet.noReset quiet.owner quiet.idle grant
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents (fullImageKeyboardCursorStoreBeats before.bus.machine.arch)) (fullImageKeyboardCursorStoreBeats before.bus.machine.arch)
      (fullImageKeyboardCursorStoreRetired profiles before) before.inputs := by
    rw [platform,quiet.world]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _ parsed quiet.idle quiet.acknowledge none _
      (fullImageKeyboardCursorStoreWritten before) (fullImageKeyboardCursorStoreArch before.bus.machine.arch) rfl history
      (fullImage_keyboard_cursor_store_action profiles before.bus.machine.arch)
  have operate : InputControl.CanOperate before := ⟨quiet.noReset,quiet.previousReset,by rw [quiet.running];decide⟩
  exact .ordinary _ _ _ (InputControl.Step.instruction before parsed.events _ _ (fullImageKeyboardCursorStoreRetired profiles before)
    before.inputs operate quiet.boundary quiet.running quiet.decision epoch)

theorem fullImage_keyboard_cursor_store_returned_frame (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImageKeyboardCursorStoreReturned profiles before).bus.machine.arch=fullImageKeyboardCursorStoreArch before.bus.machine.arch ∧
    (fullImageKeyboardCursorStoreReturned profiles before).bus.machine.prefetch.bytes=[] ∧
    (fullImageKeyboardCursorStoreReturned profiles before).bus.machine.prefetch.nextOffset=16 ∧
    (fullImageKeyboardCursorStoreReturned profiles before).bus.machine.arch.regs=before.bus.machine.arch.regs ∧
    (fullImageKeyboardCursorStoreReturned profiles before).bus.machine.arch.segments=before.bus.machine.arch.segments ∧
    (fullImageKeyboardCursorStoreReturned profiles before).bus.machine.arch.memory=fullImageKeyboardCursorStoreWorld before.bus.machine.arch ∧
    (fullImageKeyboardCursorStoreReturned profiles before).bus.machine.arch.flags=before.bus.machine.arch.flags ∧
    (fullImageKeyboardCursorStoreReturned profiles before).bus.machine.arch.ip=before.bus.machine.arch.ip+4 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
theorem fullImage_keyboard_cursor_store_returned_control (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) :
    (fullImageKeyboardCursorStoreReturned profiles before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageKeyboardCursorStoreReturned profiles before).bus.machine.mode = .running ∧
    (fullImageKeyboardCursorStoreReturned profiles before).previousReset = before.previousReset ∧
    (fullImageKeyboardCursorStoreReturned profiles before).phase = before.phase ∧
    (fullImageKeyboardCursorStoreReturned profiles before).bus.cycleActive = before.bus.cycleActive ∧
    (fullImageKeyboardCursorStoreReturned profiles before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageKeyboardCursorStoreReturned profiles before).bus.machine.locked = false ∧
    (fullImageKeyboardCursorStoreReturned profiles before).bus.machine.pending.nmi = before.bus.machine.pending.nmi ∧
    (fullImageKeyboardCursorStoreReturned profiles before).bus.machine.arch.flags.trap = before.bus.machine.arch.flags.trap := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_keyboard_cursor_store_returned_decision (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageKeyboardCursorStoreReturned profiles before).bus.machine.arch.flags
      (fullImageKeyboardCursorStoreReturned profiles before).bus.machine.pending
      (fullImageKeyboardCursorStoreReturned profiles before).bus.machine.recognition
      (fullImageKeyboardCursorStoreReturned profiles before).inputs.intr = .executeNext := by
    cases sampling : profiles.trapSampling <;>
      simp [fullImageKeyboardCursorStoreReturned,fullImageKeyboardCursorStoreRetired,fullImageKeyboardCursorStoreData,fullImageKeyboardCursorStoreWritten,InputControl.afterInstruction,ExecutionPhases.retire,ExecutionPhases.begin,ExecutionPhases.refreshed,
        fullImageFreshFourEvenConsumed,fullImageKeyboardCursorStoreDecoded,
        Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.trapAt,
        Retirement.windowFor,ExecutionData.beginInstruction,fullImageKeyboardCursorStoreArch,OperandBus.refresh,OperandBus.ramPlatform,ExecutionData.advance,

        InterruptControl.chooseBoundary,SectorLisp.X86.setIp,sampling,noNmi,noIntr,noTrap]

theorem fullImage_keyboard_cursor_store_returned_noGrant (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageKeyboardCursorStoreReturned profiles before).bus
      (fullImageKeyboardCursorStoreReturned profiles before).inputs.hold = none := by
    simpa [fullImageKeyboardCursorStoreReturned,fullImageKeyboardCursorStoreRetired,fullImageKeyboardCursorStoreData,fullImageKeyboardCursorStoreWritten,BusControl.grantDecision,InputControl.afterInstruction,ExecutionPhases.retire,fullImageKeyboardCursorStoreDecoded,
      Retirement.finishData,Retirement.needsQueueReset,ExecutionPhases.begin,ExecutionPhases.refreshed,ExecutionData.beginInstruction,
      fullImageFreshFourEvenConsumed,fullImageFreshFourOddConsumed,unlocked] using noGrant

theorem fullImage_keyboard_cursor_store_returned_ready (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) (pre : FullImageNativeEventReady before before) :
    FullImageNativeEventReady before (fullImageKeyboardCursorStoreReturned profiles before) := by
  obtain ⟨owner,running,reset,phase,idle,ack,unlocked,nmi,trap⟩ := fullImage_keyboard_cursor_store_returned_control profiles before
  exact ⟨rfl,rfl,owner.trans pre.owner,running,pre.noReset,reset.trans pre.previousReset,
    phase.trans pre.boundary,idle.trans pre.idle,ack.trans pre.acknowledge,unlocked,nmi.trans pre.noNmi,pre.noIntr,
    trap.trans pre.noTrap,fullImage_keyboard_cursor_store_returned_noGrant profiles before pre.unlocked pre.noGrant,
    fullImage_keyboard_cursor_store_returned_decision profiles before pre.noNmi pre.noIntr pre.noTrap⟩

end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_keyboard_cursor_store_event_step
#print axioms SlispCompiler.Correctness.fullImage_keyboard_cursor_store_returned_frame
#print axioms SlispCompiler.Correctness.fullImage_keyboard_cursor_store_returned_control
#print axioms SlispCompiler.Correctness.fullImage_keyboard_cursor_store_returned_decision
#print axioms SlispCompiler.Correctness.fullImage_keyboard_cursor_store_returned_noGrant
#print axioms SlispCompiler.Correctness.fullImage_keyboard_cursor_store_returned_ready
