import SlispCompiler.Correctness.FullImageGcRepPrimitive

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

theorem fullImageGcEpoch_append {World : Type} {platform : OperandBus.Platform World}
    {before middle after : ExecutionPhases.State World}
    {inputs middleInputs finalInputs : Inputs} {events tail : List EpochInput.Event}
    {beats rest : List BusAccess.Beat}
    (first : EpochInput.Steps platform before inputs events beats middle middleInputs)
    (second : EpochInput.Steps platform middle middleInputs tail rest after finalInputs) :
    EpochInput.Steps platform before inputs (events++tail) (beats++rest) after finalInputs := by
  induction first with
  | refl state inputs noReset => exact second
  | sampled before after inputs nextInputs finalInputs events beats
      noReset nextNoReset dataPhase history ih =>
    exact EpochInput.Steps.sampled _ _ _ _ _ _ _ noReset nextNoReset dataPhase (ih second)
  | control before middle after inputs finalInputs event events beats
      noReset dataPhase allowed requests transition phase sameWorld history ih =>
    exact EpochInput.Steps.control _ _ _ _ _ _ _ _ noReset dataPhase allowed requests
      transition phase sameWorld (ih second)
  | response before after inputs finalInputs completed world beat events beats
      noReset dataPhase owner actualResponse cycle history ih =>
    exact EpochInput.Steps.response _ _ _ _ _ _ _ _ _ noReset dataPhase owner
      actualResponse cycle (ih second)

private theorem gcRam_closedCycle (bus : BusControl.State)
    (idle : bus.cycleActive = false) :
    { { bus with cycleActive := true } with cycleActive := false } = bus := by
  change { bus with cycleActive := false } = bus
  rw [← idle]

/-- A real RAM response is bracketed by a started and completed CPU cycle.
The no-grant hypothesis is an ownership/pin condition, not a successful bus
history. The exact two-event epoch is constructed from the model's rules. -/
theorem fullImageGcRam_epoch_one {before : ExecutionPhases.State Memory}
    {inputs : Inputs} {beat : BusAccess.Beat} {memory : Memory}
    (phase : before.phase = .data) (noReset : inputs.reset = false)
    (owner : before.bus.machine.busOwner = .cpu) (idle : before.bus.cycleActive = false)
    (noGrant : BusControl.grantDecision before.bus inputs.hold = none)
    (response : BusAccess.RamStep before.world beat memory) :
    EpochInput.Steps OperandBus.ramPlatform before inputs
      [.control .busCycleStarted,.response beat] [beat]
      ⟨.data,ExecutionPhases.refreshed OperandBus.ramPlatform before.bus memory,memory⟩ inputs := by
  let active : ExecutionPhases.State Memory :=
    { before with bus := { before.bus with cycleActive := true } }
  refine EpochInput.Steps.control before active _ inputs inputs .busCycleStarted _ _
    noReset phase (by trivial) (by trivial)
    (BusControl.Step.cycleStarted before.bus inputs.hold owner idle noGrant) phase rfl ?_
  refine EpochInput.Steps.response active _ inputs inputs before.bus memory beat [] []
    noReset phase owner response ?_ (EpochInput.Steps.refl _ inputs noReset)
  simpa only [active,gcRam_closedCycle before.bus idle] using
    (BusControl.Step.cycleCompleted { before.bus with cycleActive := true } inputs.hold rfl)

def fullImageGcMovsbEpochEvents (st : ArchitecturalState) : List EpochInput.Event :=
  let value := st.memory (StringData.sourceTarget st none)
  [.control .busCycleStarted,
   .response (.readByte (.memory (StringData.sourceTarget st none)) value),
   .control .busCycleStarted,
   .response (.writeByte (.memory (StringData.destinationTarget st)) value)]

/-- Both MOVSB beats use actual RAM and actual CPU cycles in one input epoch.
Register writeback remains at the REP primitive boundary, while the bus's RAM
snapshot reflects the actual write. Current pins and control state are retained. -/
theorem fullImageGcMovsb_ram_epoch {before : ExecutionPhases.State Memory}
    {inputs : Inputs} (phase : before.phase = .data) (noReset : inputs.reset = false)
    (owner : before.bus.machine.busOwner = .cpu) (idle : before.bus.cycleActive = false)
    (noGrant : BusControl.grantDecision before.bus inputs.hold = none)
    (coherent : before.world = before.bus.machine.arch.memory) :
    EpochInput.Steps OperandBus.ramPlatform before inputs
      (fullImageGcMovsbEpochEvents before.bus.machine.arch)
      (fullImageGcMovsbBeats before.bus.machine.arch)
      ⟨.data,ExecutionPhases.refreshed OperandBus.ramPlatform before.bus
        (SectorLisp.X86.movsbData before.bus.machine.arch).memory,
        (SectorLisp.X86.movsbData before.bus.machine.arch).memory⟩ inputs := by
  let st := before.bus.machine.arch
  let value := st.memory (StringData.sourceTarget st none)
  let readBeat : BusAccess.Beat := .readByte (.memory (StringData.sourceTarget st none)) value
  let writeBeat : BusAccess.Beat := .writeByte (.memory (StringData.destinationTarget st)) value
  have readResponse : BusAccess.RamStep before.world readBeat before.world := by
    rw [coherent]
    exact BusAccess.RamStep.readByte _ _
  have refresh : ExecutionPhases.refreshed OperandBus.ramPlatform before.bus before.world =
      before.bus := by rw [coherent]; rfl
  have beforeEq : (⟨.data,before.bus,before.world⟩ : ExecutionPhases.State Memory) = before := by
    rw [← phase]
  have first : EpochInput.Steps OperandBus.ramPlatform before inputs
      [.control .busCycleStarted,.response readBeat] [readBeat] before inputs := by
    simpa only [refresh,beforeEq] using
      (fullImageGcRam_epoch_one phase noReset owner idle noGrant readResponse)
  have writeResponse : BusAccess.RamStep before.world writeBeat
      (SectorLisp.X86.movsbData st).memory := by
    rw [coherent]
    exact BusAccess.RamStep.writeByte _ _ _
  have second := fullImageGcRam_epoch_one phase noReset owner idle noGrant writeResponse
  exact fullImageGcEpoch_append first second

end SlispCompiler.Correctness
