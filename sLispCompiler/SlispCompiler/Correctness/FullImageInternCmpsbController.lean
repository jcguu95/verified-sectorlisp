import SlispCompiler.Correctness.FullImageInternCmpsbPrimitive
set_option autoImplicit false

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- Current RAM/control conditions sufficient to construct a non-intervened
REP run. These are state/pin properties, never an assumed execution history. -/
structure FullImageInternCmpsbRepQuiet (before : RepeatControl.State Memory) : Prop where
  owner : before.bus.machine.busOwner = .cpu
  idle : before.bus.cycleActive = false
  noAcknowledge : before.bus.acknowledge = none
  noGrant : BusControl.grantDecision before.bus before.inputs.hold = none
  noReset : before.inputs.reset = false
  coherent : before.world = before.bus.machine.arch.memory
  forward : before.bus.machine.arch.flags.direction = false
  raw : before.context.raw = [.repeat .f3]
  operation : before.context.operation = .cmps
  width : before.context.width = .byte
  kind : before.context.repeatKind = .f3
  decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags
    before.bus.machine.pending before.bus.machine.recognition before.inputs.intr = .executeNext

def fullImageInternCmpsbRepByteArch (before : RepeatControl.State Memory) : ArchitecturalState :=
  SectorLisp.X86.setReg (SectorLisp.X86.cmpsbData before.bus.machine.arch) .cx
    (before.bus.machine.arch.regs .cx-1)

def fullImageInternCmpsbRepByteBus (before : RepeatControl.State Memory) : BusControl.State :=
  before.bus

def fullImageInternCmpsbRepByte (before : RepeatControl.State Memory) : RepeatControl.State Memory :=
  RepeatControl.afterPrimitive before (fullImageInternCmpsbRepByteBus before)
    (fullImageInternCmpsbRepByteArch before) before.world before.inputs
    (((before.bus.machine.arch.regs .cx-1) != 0) && (SectorLisp.X86.cmpsbData before.bus.machine.arch).flags.zero)

def fullImageInternCmpsbRepResumed (before : RepeatControl.State Memory) : RepeatControl.State Memory :=
  { fullImageInternCmpsbRepByte before with phase := .iteration }

theorem fullImageInternCmpsbRepByte_quiet {before : RepeatControl.State Memory}
    (quiet : FullImageInternCmpsbRepQuiet before) : FullImageInternCmpsbRepQuiet (fullImageInternCmpsbRepByte before) := by
  refine ⟨quiet.owner,quiet.idle,quiet.noAcknowledge,?_,quiet.noReset,quiet.coherent,
    quiet.forward,quiet.raw,quiet.operation,quiet.width,quiet.kind,?_⟩
  · change BusControl.grantDecision before.bus before.inputs.hold = none
    exact quiet.noGrant
  · change InterruptControl.chooseBoundary before.bus.machine.arch.flags
      before.bus.machine.pending before.bus.machine.recognition before.inputs.intr = .executeNext
    exact quiet.decision

theorem FullImageInternCmpsbRepQuiet.withPhase {before : RepeatControl.State Memory}
    (quiet : FullImageInternCmpsbRepQuiet before) (phase : RepeatControl.Phase Memory) :
    FullImageInternCmpsbRepQuiet { before with phase := phase } :=
  ⟨quiet.owner,quiet.idle,quiet.noAcknowledge,quiet.noGrant,quiet.noReset,
    quiet.coherent,quiet.forward,quiet.raw,quiet.operation,quiet.width,quiet.kind,quiet.decision⟩

theorem fullImageInternCmpsbRepResumed_quiet {before : RepeatControl.State Memory}
    (quiet : FullImageInternCmpsbRepQuiet before) : FullImageInternCmpsbRepQuiet (fullImageInternCmpsbRepResumed before) :=
  (fullImageInternCmpsbRepByte_quiet quiet).withPhase .iteration

/- A nonzero CMPSB primitive constructs both RAM-read cycles and derives
continuation from decremented CX and new ZF. Aided by Muse Spark and Codex. -/
theorem fullImageInternCmpsbRep_byte_step {before : RepeatControl.State Memory}
    {environment : InterruptLifecycle.Environment Memory} (profiles : ExecutionData.Profiles)
    (platform : environment.platform = OperandBus.ramPlatform)
    (quiet : FullImageInternCmpsbRepQuiet before) (phase : before.phase = .iteration)
    (nonempty : before.bus.machine.arch.regs .cx ≠ 0) :
    RepeatControl.Step environment profiles before
      (.primitive (fullImageGcReadEpochEvents (fullImageInternCmpsbBeats before.bus.machine.arch))
        (fullImageInternCmpsbBeats before.bus.machine.arch) before.inputs)
      (fullImageInternCmpsbRepByte before) := by
  let after : ExecutionPhases.State Memory :=
    ⟨.data,before.bus,before.world⟩
  have history : EpochInput.Steps environment.platform
      ⟨.data,before.bus,before.world⟩ before.inputs
      (fullImageGcReadEpochEvents (fullImageInternCmpsbBeats before.bus.machine.arch))
      (fullImageInternCmpsbBeats before.bus.machine.arch) after before.inputs := by
    rw [platform]
    exact fullImage_intern_cmpsb_ram_epoch rfl quiet.noReset quiet.owner quiet.idle quiet.noGrant quiet.coherent
  have body : StringBus.RepeatStep environment.platform (RepeatControl.selected before)
      before.context.repeatKind before.context.operation before.context.width
      before.bus.machine.arch before.world (fullImageInternCmpsbBeats before.bus.machine.arch)
      (fullImageInternCmpsbRepByteArch before) after.world (((before.bus.machine.arch.regs .cx-1) != 0) && (SectorLisp.X86.cmpsbData before.bus.machine.arch).flags.zero) := by
    dsimp only [after]
    rw [platform,quiet.kind,quiet.operation,quiet.width,quiet.coherent]
    simp only [RepeatControl.selected,quiet.raw,ExecutionData.selectedSegment]
    exact fullImage_intern_cmpsb_ram_repeat before.bus.machine.arch quiet.forward nonempty
  exact RepeatControl.Step.primitive before after (fullImageInternCmpsbRepByteArch before)
    (fullImageGcReadEpochEvents (fullImageInternCmpsbBeats before.bus.machine.arch))
    (fullImageInternCmpsbBeats before.bus.machine.arch) before.inputs _ phase quiet.noReset history
    quiet.idle quiet.noAcknowledge body

def fullImageInternCmpsbRepZero (before : RepeatControl.State Memory) : RepeatControl.State Memory :=
  RepeatControl.afterPrimitive before before.bus before.bus.machine.arch before.world before.inputs false

theorem fullImageInternCmpsbRep_zero_step {before : RepeatControl.State Memory}
    {environment : InterruptLifecycle.Environment Memory} (profiles : ExecutionData.Profiles)
    (platform : environment.platform = OperandBus.ramPlatform)
    (quiet : FullImageInternCmpsbRepQuiet before) (phase : before.phase = .iteration)
    (empty : before.bus.machine.arch.regs .cx = 0) :
    RepeatControl.Step environment profiles before (.primitive [] [] before.inputs)
      (fullImageInternCmpsbRepZero before) := by
  have body : StringBus.RepeatStep environment.platform (RepeatControl.selected before)
      before.context.repeatKind before.context.operation before.context.width
      before.bus.machine.arch before.world [] before.bus.machine.arch before.world false := by
    rw [platform,quiet.kind,quiet.operation,quiet.width,quiet.coherent]
    simp only [RepeatControl.selected,quiet.raw,ExecutionData.selectedSegment]
    exact StringBus.RepeatStep.zero _ _ empty (by simp [StringData.repeatContinues,empty])
  exact RepeatControl.Step.primitive before ⟨.data,before.bus,before.world⟩
    before.bus.machine.arch [] [] before.inputs false phase quiet.noReset
    (by rw [platform]; exact EpochInput.Steps.refl _ _ quiet.noReset)
    quiet.idle quiet.noAcknowledge body

theorem fullImageInternCmpsbRep_finish_arch (profiles : ExecutionData.Profiles)
    (before : RepeatControl.State Memory) :
    (RepeatControl.finish profiles before).bus.machine.arch =
      SectorLisp.X86.setIp before.bus.machine.arch
        (before.context.original.arch.ip + BitVec.ofNat 16 before.context.length) := rfl

theorem fullImageInternCmpsbRep_finish_prefetch (profiles : ExecutionData.Profiles)
    (before : RepeatControl.State Memory) :
    (RepeatControl.finish profiles before).bus.machine.prefetch = before.bus.machine.prefetch := rfl

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullImageInternCmpsbRepByte_quiet

#print axioms SlispCompiler.Correctness.fullImageInternCmpsbRep_byte_step

#print axioms SlispCompiler.Correctness.fullImageInternCmpsbRep_zero_step
