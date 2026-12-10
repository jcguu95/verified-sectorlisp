import SectorLisp.Intel8086.EpochInput
import SectorLisp.Intel8086.InputControl
import SectorLisp.Intel8086.StringData

namespace SectorLisp.Intel8086
namespace StosWordAbort

/-- A typed STOSW bus primitive, not a universal CPU transition. The original
architecture freezes actual ES:DI and AX. Decode/REP dispatch must prove this
is the next permitted primitive; no caller-selected address/value is used. -/
inductive Phase where
  | aligned | lowByte | highByte | completed | resetHeld
  deriving DecidableEq, Repr

structure State (World : Type) where
  original : ArchitecturalState
  frame : ExecutionPhases.State World
  inputs : Inputs
  phase : Phase

def target {World : Type} (state : State World) : BusAccess.Target :=
  .memory (StringData.destinationTarget state.original)

def value {World : Type} (state : State World) : Word := state.original.regs .ax

def start {World : Type} (bus : BusControl.State) (world : World) (inputs : Inputs) : State World :=
  { original := bus.machine.arch
    frame := ⟨.data, bus, world⟩
    inputs := inputs
    phase := if (BusAccess.Target.memory (StringData.destinationTarget bus.machine.arch)).aligned
      then .aligned else .lowByte }

inductive Start {World : Type} : BusControl.State → World → Inputs → State World → Prop where
  | typed (bus : BusControl.State) (world : World) (inputs : Inputs)
      (running : bus.machine.mode = .running) (idle : bus.cycleActive = false)
      (noAcknowledge : bus.acknowledge = none) (noReset : inputs.reset = false) :
      Start bus world inputs (start bus world inputs)

def afterResponse {World : Type} (platform : OperandBus.Platform World)
    (before : State World) (bus : BusControl.State) (world : World) (phase : Phase) : State World :=
  { before with
    frame := ⟨.data, ExecutionPhases.refreshed platform bus world, world⟩
    phase := phase }

def resetHeld {World : Type} (before : State World) (inputs : Inputs) : State World :=
  { before with
    frame := { before.frame with
      bus := { before.frame.bus with
        machine := { before.frame.bus.machine with mode := .resetHeld }
        cycleActive := false
        acknowledge := none } }
    inputs := inputs
    phase := .resetHeld }

inductive Event where
  | sampled (inputs : Inputs)
  | control (event : BusControl.Event)
  | response (beat : BusAccess.Beat)
  | reset (inputs : Inputs)

/-- Each write occurs only with that exact device response and a completed
active CPU bus cycle. There is no speculative second write, register/index
writeback, CX decrement, or instruction retirement in this primitive. -/
inductive Step {World : Type} (platform : OperandBus.Platform World) :
    State World → Event → State World → Prop where
  | sampled (before : State World) (inputs : Inputs)
      (active : before.phase ≠ .resetHeld) (low : before.inputs.reset = false)
      (nextLow : inputs.reset = false) :
      Step platform before (.sampled inputs)
        { before with frame := EpochInput.sampleFrame before.frame inputs, inputs := inputs }
  | control (before : State World) (event : BusControl.Event) (bus : BusControl.State)
      (active : before.phase ≠ .resetHeld) (low : before.inputs.reset = false)
      (allowed : EpochInput.ControlEvent event)
      (requests : EpochInput.RequestsMatch before.inputs event)
      (transition : BusControl.Step before.frame.bus before.inputs.hold event bus none) :
      Step platform before (.control event) { before with frame := { before.frame with bus := bus } }
  | aligned (before : State World) (world : World) (bus : BusControl.State)
      (phase : before.phase = .aligned) (low : before.inputs.reset = false)
      (aligned : (target before).aligned = true) (owner : before.frame.bus.machine.busOwner = .cpu)
      (response : platform.bus.step before.frame.world
        (.writeAlignedWord (target before) (value before)) world)
      (cycle : BusControl.Step before.frame.bus before.inputs.hold .busCycleCompleted bus none) :
      Step platform before (.response (.writeAlignedWord (target before) (value before)))
        (afterResponse platform before bus world .completed)
  | lowByte (before : State World) (world : World) (bus : BusControl.State)
      (phase : before.phase = .lowByte) (low : before.inputs.reset = false)
      (odd : (target before).aligned = false) (owner : before.frame.bus.machine.busOwner = .cpu)
      (response : platform.bus.step before.frame.world
        (.writeByte (target before) (BusAccess.lowByte (value before))) world)
      (cycle : BusControl.Step before.frame.bus before.inputs.hold .busCycleCompleted bus none) :
      Step platform before (.response (.writeByte (target before) (BusAccess.lowByte (value before))))
        (afterResponse platform before bus world .highByte)
  | highByte (before : State World) (world : World) (bus : BusControl.State)
      (phase : before.phase = .highByte) (low : before.inputs.reset = false)
      (odd : (target before).aligned = false) (owner : before.frame.bus.machine.busOwner = .cpu)
      (response : platform.bus.step before.frame.world
        (.writeByte (target before).next (BusAccess.highByte (value before))) world)
      (cycle : BusControl.Step before.frame.bus before.inputs.hold .busCycleCompleted bus none) :
      Step platform before (.response (.writeByte (target before).next (BusAccess.highByte (value before))))
        (afterResponse platform before bus world .completed)
  | reset (before : State World) (inputs : Inputs) (high : inputs.reset = true) :
      Step platform before (.reset inputs) (resetHeld before inputs)

inductive Steps {World : Type} (platform : OperandBus.Platform World) :
    State World → List Event → State World → Prop where
  | refl (state : State World) : Steps platform state [] state
  | next {before middle after : State World} {event : Event} {events : List Event} :
      Step platform before event middle → Steps platform middle events after →
      Steps platform before (event :: events) after

/-- Abort requires only an actual finite legal prefix. It never requires a
future successful full write/Action or a device response after RESET. -/
inductive Abort {World : Type} (platform : OperandBus.Platform World) :
    BusControl.State → World → Inputs → List Event → State World → Prop where
  | fromPrefix (bus : BusControl.State) (world : World) (inputs highInputs : Inputs)
      (began middle : State World) (events : List Event)
      (initial : Start bus world inputs began)
      (history : Steps platform began events middle) (high : highInputs.reset = true) :
      Abort platform bus world inputs (events ++ [.reset highInputs]) (resetHeld middle highInputs)

def asInput {World : Type} (state : State World) : InputControl.State World :=
  { bus := state.frame.bus, world := state.frame.world, inputs := state.inputs
    previousReset := false, phase := .boundary }

inductive Export {World : Type} : State World → InputControl.State World → Prop where
  | held (state : State World) (phase : state.phase = .resetHeld)
      (high : state.inputs.reset = true) :
      Export state (InputControl.resetHeld (asInput state) state.inputs)

theorem target_is_actual_es_di {World : Type} (state : State World) :
    target state = .memory (SectorLisp.X86.physical
      (state.original.segments .es) (state.original.regs .di)) := rfl

theorem value_is_actual_ax {World : Type} (state : State World) :
    value state = state.original.regs .ax := rfl

theorem reset_preserves_completed_effects {World : Type} (state : State World) (inputs : Inputs) :
    (resetHeld state inputs).frame.world = state.frame.world ∧
    (resetHeld state inputs).frame.bus.machine.arch = state.frame.bus.machine.arch := ⟨rfl, rfl⟩

theorem reset_does_not_retire_di_cx {World : Type} (state : State World) (inputs : Inputs) :
    (resetHeld state inputs).frame.bus.machine.arch.regs .di = state.frame.bus.machine.arch.regs .di ∧
    (resetHeld state inputs).frame.bus.machine.arch.regs .cx = state.frame.bus.machine.arch.regs .cx :=
  ⟨rfl, rfl⟩

theorem original_is_frozen {World : Type} {platform : OperandBus.Platform World}
    {before after : State World} {event : Event} (step : Step platform before event after) :
    after.original = before.original := by
  cases step <;> rfl

theorem reset_blocks_nonreset_step {World : Type} {platform : OperandBus.Platform World}
    {before after : State World} {event : Event} (phase : before.phase = .resetHeld)
    (step : Step platform before event after) :
    ∃ inputs, event = .reset inputs := by
  cases step <;> simp_all


/-- Only an actual response event changes the device world; reset and
sampling/arbitration cannot create an unperformed write effect. -/
theorem no_response_no_device_effect {World : Type}
    {platform : OperandBus.Platform World} {before after : State World} {event : Event}
    (step : Step platform before event after)
    (notResponse : ∀ beat, event ≠ .response beat) :
    after.frame.world = before.frame.world := by
  cases step
  all_goals first | rfl | exact False.elim (notResponse _ rfl)


/-- This bus primitive has no architectural register writeback. In particular
an aborted STOSW does not invent the pending DI update or REP CX decrement. -/
theorem step_has_no_register_writeback {World : Type}
    {platform : OperandBus.Platform World} {before after : State World} {event : Event}
    (step : Step platform before event after) :
    after.frame.bus.machine.arch.regs = before.frame.bus.machine.arch.regs := by
  cases step
  all_goals first
    | rfl
    | have frame := BusControl.step_preserves_execution (by assumption)
      simpa only [afterResponse, ExecutionPhases.refreshed, OperandBus.refresh] using
        congrArg (fun arch : ArchitecturalState => arch.regs) frame.1

theorem prefix_has_no_register_writeback {World : Type}
    {platform : OperandBus.Platform World} {before after : State World} {events : List Event}
    (history : Steps platform before events after) :
    after.frame.bus.machine.arch.regs = before.frame.bus.machine.arch.regs := by
  induction history with
  | refl state => rfl
  | next step rest ih => exact ih.trans (step_has_no_register_writeback step)

/- These relations stop at completed bus-response boundaries. RESET during
an uncompleted T1/T2/T3/Tw transaction, decode/REP next-action legality and
physical INTA cycles remain OPEN. No complete CPU/silicon theorem is claimed. -/

end StosWordAbort
end SectorLisp.Intel8086

#print axioms SectorLisp.Intel8086.StosWordAbort.target_is_actual_es_di
#print axioms SectorLisp.Intel8086.StosWordAbort.value_is_actual_ax
#print axioms SectorLisp.Intel8086.StosWordAbort.reset_preserves_completed_effects
#print axioms SectorLisp.Intel8086.StosWordAbort.reset_does_not_retire_di_cx
#print axioms SectorLisp.Intel8086.StosWordAbort.original_is_frozen
#print axioms SectorLisp.Intel8086.StosWordAbort.reset_blocks_nonreset_step

#print axioms SectorLisp.Intel8086.StosWordAbort.no_response_no_device_effect

#print axioms SectorLisp.Intel8086.StosWordAbort.step_has_no_register_writeback
#print axioms SectorLisp.Intel8086.StosWordAbort.prefix_has_no_register_writeback
