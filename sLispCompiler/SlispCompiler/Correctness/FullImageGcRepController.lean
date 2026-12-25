import SlispCompiler.Correctness.FullImageGcRamEpoch

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- Current RAM/control conditions sufficient to construct a non-intervened
REP run. These are state/pin properties, never an assumed execution history. -/
structure FullImageGcRepQuiet (before : RepeatControl.State Memory) : Prop where
  owner : before.bus.machine.busOwner = .cpu
  idle : before.bus.cycleActive = false
  noAcknowledge : before.bus.acknowledge = none
  noGrant : BusControl.grantDecision before.bus before.inputs.hold = none
  noReset : before.inputs.reset = false
  coherent : before.world = before.bus.machine.arch.memory
  forward : before.bus.machine.arch.flags.direction = false
  raw : before.context.raw = [.repeat .f3]
  operation : before.context.operation = .movs
  width : before.context.width = .byte
  kind : before.context.repeatKind = .f3
  decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags
    before.bus.machine.pending before.bus.machine.recognition before.inputs.intr = .executeNext

def fullImageGcRepByteArch (before : RepeatControl.State Memory) : ArchitecturalState :=
  SectorLisp.X86.setReg (SectorLisp.X86.movsbData before.bus.machine.arch) .cx
    (before.bus.machine.arch.regs .cx-1)

def fullImageGcRepByteBus (before : RepeatControl.State Memory) : BusControl.State :=
  ExecutionPhases.refreshed OperandBus.ramPlatform before.bus (fullImageGcRepByteArch before).memory

def fullImageGcRepByte (before : RepeatControl.State Memory) : RepeatControl.State Memory :=
  RepeatControl.afterPrimitive before (fullImageGcRepByteBus before)
    (fullImageGcRepByteArch before) (fullImageGcRepByteArch before).memory before.inputs
    ((before.bus.machine.arch.regs .cx-1) != 0)

def fullImageGcRepResumed (before : RepeatControl.State Memory) : RepeatControl.State Memory :=
  { fullImageGcRepByte before with phase := .iteration }

theorem fullImageGcRepByte_quiet {before : RepeatControl.State Memory}
    (quiet : FullImageGcRepQuiet before) : FullImageGcRepQuiet (fullImageGcRepByte before) := by
  refine ⟨quiet.owner,quiet.idle,quiet.noAcknowledge,?_,quiet.noReset,rfl,
    quiet.forward,quiet.raw,quiet.operation,quiet.width,quiet.kind,?_⟩
  · change BusControl.grantDecision before.bus before.inputs.hold = none
    exact quiet.noGrant
  · change InterruptControl.chooseBoundary before.bus.machine.arch.flags
      before.bus.machine.pending before.bus.machine.recognition before.inputs.intr = .executeNext
    exact quiet.decision

theorem FullImageGcRepQuiet.withPhase {before : RepeatControl.State Memory}
    (quiet : FullImageGcRepQuiet before) (phase : RepeatControl.Phase Memory) :
    FullImageGcRepQuiet { before with phase := phase } :=
  ⟨quiet.owner,quiet.idle,quiet.noAcknowledge,quiet.noGrant,quiet.noReset,
    quiet.coherent,quiet.forward,quiet.raw,quiet.operation,quiet.width,quiet.kind,quiet.decision⟩

theorem fullImageGcRepResumed_quiet {before : RepeatControl.State Memory}
    (quiet : FullImageGcRepQuiet before) : FullImageGcRepQuiet (fullImageGcRepResumed before) :=
  (fullImageGcRepByte_quiet quiet).withPhase .iteration

/-- A nonzero primitive is a genuine controller event with a constructed
two-beat epoch and the actual shared MOVSB data action. -/
theorem fullImageGcRep_byte_step {before : RepeatControl.State Memory}
    {environment : InterruptLifecycle.Environment Memory} (profiles : ExecutionData.Profiles)
    (platform : environment.platform = OperandBus.ramPlatform)
    (quiet : FullImageGcRepQuiet before) (phase : before.phase = .iteration)
    (nonempty : before.bus.machine.arch.regs .cx ≠ 0) :
    RepeatControl.Step environment profiles before
      (.primitive (fullImageGcMovsbEpochEvents before.bus.machine.arch)
        (fullImageGcMovsbBeats before.bus.machine.arch) before.inputs)
      (fullImageGcRepByte before) := by
  let after : ExecutionPhases.State Memory :=
    ⟨.data,fullImageGcRepByteBus before,(fullImageGcRepByteArch before).memory⟩
  have history : EpochInput.Steps environment.platform
      ⟨.data,before.bus,before.world⟩ before.inputs
      (fullImageGcMovsbEpochEvents before.bus.machine.arch)
      (fullImageGcMovsbBeats before.bus.machine.arch) after before.inputs := by
    rw [platform]
    exact fullImageGcMovsb_ram_epoch rfl quiet.noReset quiet.owner quiet.idle quiet.noGrant quiet.coherent
  have body : StringBus.RepeatStep environment.platform (RepeatControl.selected before)
      before.context.repeatKind before.context.operation before.context.width
      before.bus.machine.arch before.world (fullImageGcMovsbBeats before.bus.machine.arch)
      (fullImageGcRepByteArch before) after.world ((before.bus.machine.arch.regs .cx-1) != 0) := by
    rw [platform,quiet.kind,quiet.operation,quiet.width,quiet.coherent]
    simp only [RepeatControl.selected,quiet.raw,ExecutionData.selectedSegment]
    exact fullImageGcMovsb_ram_repeat before.bus.machine.arch quiet.forward nonempty
  exact RepeatControl.Step.primitive before after (fullImageGcRepByteArch before)
    (fullImageGcMovsbEpochEvents before.bus.machine.arch)
    (fullImageGcMovsbBeats before.bus.machine.arch) before.inputs _ phase quiet.noReset history
    quiet.idle quiet.noAcknowledge body

def fullImageGcRepZero (before : RepeatControl.State Memory) : RepeatControl.State Memory :=
  RepeatControl.afterPrimitive before before.bus before.bus.machine.arch before.world before.inputs false

theorem fullImageGcRep_zero_step {before : RepeatControl.State Memory}
    {environment : InterruptLifecycle.Environment Memory} (profiles : ExecutionData.Profiles)
    (platform : environment.platform = OperandBus.ramPlatform)
    (quiet : FullImageGcRepQuiet before) (phase : before.phase = .iteration)
    (empty : before.bus.machine.arch.regs .cx = 0) :
    RepeatControl.Step environment profiles before (.primitive [] [] before.inputs)
      (fullImageGcRepZero before) := by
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

theorem fullImageGcRep_finish_arch (profiles : ExecutionData.Profiles)
    (before : RepeatControl.State Memory) :
    (RepeatControl.finish profiles before).bus.machine.arch =
      SectorLisp.X86.setIp before.bus.machine.arch
        (before.context.original.arch.ip + BitVec.ofNat 16 before.context.length) := rfl

theorem fullImageGcRep_finish_prefetch (profiles : ExecutionData.Profiles)
    (before : RepeatControl.State Memory) :
    (RepeatControl.finish profiles before).bus.machine.prefetch = before.bus.machine.prefetch := rfl

end SlispCompiler.Correctness
