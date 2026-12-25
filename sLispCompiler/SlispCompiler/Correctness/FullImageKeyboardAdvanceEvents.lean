import SlispCompiler.Correctness.FullImageKeyboardAdvanceRam
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
/- Actual two-byte private ADD DI,BX with arithmetic action and retirement.
Aided by Muse Spark and Codex. -/
def fullImageKeyboardAdvanceData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin {before.bus with machine:=fullImageFreshTwoConsumed before.bus.machine 10} before.bus.machine.arch.memory []
def fullImageKeyboardAdvanceRetired (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImageKeyboardAdvanceDecoded.instruction before.bus.machine
    (fullImageKeyboardAdvanceData before) (fullImageKeyboardAdvanceArch before.bus.machine.arch)
def fullImageKeyboardAdvanceReturned (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageKeyboardAdvanceRetired profiles before) before.inputs

theorem fullImage_keyboard_advance_event_step {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (loaded : FullImageKeyboardQueueCodeLoaded before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs=fullImageKeyboardQueueSegment)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before)
    (next : before.bus.machine.prefetch.nextOffset=10) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageFreshTwoEvents true before.bus.machine 10)
        []
        [] before.inputs))
      (.ordinary (fullImageKeyboardAdvanceReturned profiles before)) := by
  let parsed : ExecutionData.Parsed OperandBus.ramPlatform before.bus.machine
      (fullImageFreshTwoConsumed before.bus.machine 10) before.bus.machine.arch.memory before.bus.machine.arch.memory := {
    events:=fullImageFreshTwoEvents true before.bus.machine 10,bytes:=[0x01,0xdf],decoded:=fullImageKeyboardAdvanceDecoded,
    actualParse:=rfl,exhausted:=rfl,read:=fullImage_keyboard_advance_read before.bus.machine loaded cs quiet.queue next quiet.owner }
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs parsed.events
      [] []
      (fullImageKeyboardAdvanceRetired profiles before) before.inputs := by
    rw [platform,quiet.world]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _ parsed quiet.idle quiet.acknowledge none _
      (fullImageKeyboardAdvanceData before) (fullImageKeyboardAdvanceArch before.bus.machine.arch) rfl (EpochInput.Steps.refl _ _ quiet.noReset)
      (fullImage_keyboard_advance_action profiles before.bus.machine.arch)
  have operate : InputControl.CanOperate before := ⟨quiet.noReset,quiet.previousReset,by rw [quiet.running];decide⟩
  exact .ordinary _ _ _ (InputControl.Step.instruction before parsed.events _ _ (fullImageKeyboardAdvanceRetired profiles before)
    before.inputs operate quiet.boundary quiet.running quiet.decision epoch)

theorem fullImage_keyboard_advance_returned_frame (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImageKeyboardAdvanceReturned profiles before).bus.machine.arch=fullImageKeyboardAdvanceArch before.bus.machine.arch ∧
    (fullImageKeyboardAdvanceReturned profiles before).bus.machine.prefetch.bytes=[] ∧
    (fullImageKeyboardAdvanceReturned profiles before).bus.machine.prefetch.nextOffset=12 ∧
    (fullImageKeyboardAdvanceReturned profiles before).bus.machine.arch.regs .di=Arithmetic.aluResult .word .add (before.bus.machine.arch.regs .di) (before.bus.machine.arch.regs .bx) before.bus.machine.arch.flags.carry ∧
    (∀ reg,reg≠.di → (fullImageKeyboardAdvanceReturned profiles before).bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
    (fullImageKeyboardAdvanceReturned profiles before).bus.machine.arch.segments=before.bus.machine.arch.segments ∧
    (fullImageKeyboardAdvanceReturned profiles before).bus.machine.arch.memory=before.bus.machine.arch.memory ∧
    (fullImageKeyboardAdvanceReturned profiles before).bus.machine.arch.flags.trap=before.bus.machine.arch.flags.trap ∧
    (fullImageKeyboardAdvanceReturned profiles before).bus.machine.arch.ip=before.bus.machine.arch.ip+2 := by
  refine ⟨rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,rfl⟩
  intro reg apart
  change (if reg=.di then _ else before.bus.machine.arch.regs reg)=_
  exact ite_eq_right apart
theorem fullImage_keyboard_advance_returned_control (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) :
    (fullImageKeyboardAdvanceReturned profiles before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageKeyboardAdvanceReturned profiles before).bus.machine.mode = .running ∧
    (fullImageKeyboardAdvanceReturned profiles before).previousReset = before.previousReset ∧
    (fullImageKeyboardAdvanceReturned profiles before).phase = before.phase ∧
    (fullImageKeyboardAdvanceReturned profiles before).bus.cycleActive = before.bus.cycleActive ∧
    (fullImageKeyboardAdvanceReturned profiles before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageKeyboardAdvanceReturned profiles before).bus.machine.locked = false ∧
    (fullImageKeyboardAdvanceReturned profiles before).bus.machine.pending.nmi = before.bus.machine.pending.nmi ∧
    (fullImageKeyboardAdvanceReturned profiles before).bus.machine.arch.flags.trap = before.bus.machine.arch.flags.trap := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_keyboard_advance_returned_decision (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageKeyboardAdvanceReturned profiles before).bus.machine.arch.flags
      (fullImageKeyboardAdvanceReturned profiles before).bus.machine.pending
      (fullImageKeyboardAdvanceReturned profiles before).bus.machine.recognition
      (fullImageKeyboardAdvanceReturned profiles before).inputs.intr = .executeNext := by
    cases sampling : profiles.trapSampling <;>
      simp [fullImageKeyboardAdvanceReturned,fullImageKeyboardAdvanceRetired,fullImageKeyboardAdvanceData,InputControl.afterInstruction,ExecutionPhases.retire,ExecutionPhases.begin,
        fullImageFreshTwoConsumed,fullImageKeyboardAdvanceDecoded,
        Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.trapAt,
        Retirement.windowFor,ExecutionData.beginInstruction,fullImageKeyboardAdvanceArch,ArithmeticBus.flagged,OperandBus.refresh,Arithmetic.aluFlags,Arithmetic.carryFlags,SectorLisp.X86.setReg,ExecutionData.advance,

        InterruptControl.chooseBoundary,SectorLisp.X86.setIp,sampling,noNmi,noIntr,noTrap]

theorem fullImage_keyboard_advance_returned_noGrant (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageKeyboardAdvanceReturned profiles before).bus
      (fullImageKeyboardAdvanceReturned profiles before).inputs.hold = none := by
    simpa [fullImageKeyboardAdvanceReturned,fullImageKeyboardAdvanceRetired,fullImageKeyboardAdvanceData,BusControl.grantDecision,InputControl.afterInstruction,ExecutionPhases.retire,fullImageKeyboardAdvanceDecoded,
      Retirement.finishData,Retirement.needsQueueReset,ExecutionPhases.begin,ExecutionData.beginInstruction,
      fullImageFreshTwoConsumed,unlocked] using noGrant

theorem fullImage_keyboard_advance_returned_ready (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) (pre : FullImageNativeEventReady before before) :
    FullImageNativeEventReady before (fullImageKeyboardAdvanceReturned profiles before) := by
  obtain ⟨owner,running,reset,phase,idle,ack,unlocked,nmi,trap⟩ := fullImage_keyboard_advance_returned_control profiles before
  exact ⟨rfl,rfl,owner.trans pre.owner,running,pre.noReset,reset.trans pre.previousReset,
    phase.trans pre.boundary,idle.trans pre.idle,ack.trans pre.acknowledge,unlocked,nmi.trans pre.noNmi,pre.noIntr,
    trap.trans pre.noTrap,fullImage_keyboard_advance_returned_noGrant profiles before pre.unlocked pre.noGrant,
    fullImage_keyboard_advance_returned_decision profiles before pre.noNmi pre.noIntr pre.noTrap⟩

end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_keyboard_advance_event_step
#print axioms SlispCompiler.Correctness.fullImage_keyboard_advance_returned_frame
#print axioms SlispCompiler.Correctness.fullImage_keyboard_advance_returned_control
#print axioms SlispCompiler.Correctness.fullImage_keyboard_advance_returned_decision
#print axioms SlispCompiler.Correctness.fullImage_keyboard_advance_returned_noGrant
#print axioms SlispCompiler.Correctness.fullImage_keyboard_advance_returned_ready
