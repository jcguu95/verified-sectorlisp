import SectorLisp.Intel8086.RequestObservation
import SectorLisp.Intel8086.InputControl

namespace SectorLisp.Intel8086
namespace RequestEpochInput

abbrev State (World : Type) := RequestObservation.State World

inductive Event where
  | arbitration (event : RequestObservation.Event)
  | response (beat : BusAccess.Beat)
  | reset (inputs : Inputs)

def responded {World : Type} (platform : OperandBus.Platform World) (before : State World)
    (completed : BusControl.State) (world : World) : State World :=
  { frame := ⟨.data, ExecutionPhases.refreshed platform completed world, world⟩
    inputs := before.inputs
    awaiting := before.awaiting }

/-- RESET aborts this finite data epoch, preserving every actual device
response already executed. No future device response is demanded and no
partial write is rolled back. CPU RESET release/initialization remains the
existing InputControl protocol, not an identity continuation of this epoch. -/
def resetHeld {World : Type} (before : State World) (inputs : Inputs) : State World :=
  { frame := { before.frame with bus := { before.frame.bus with
      machine := { before.frame.bus.machine with mode := .resetHeld }
      cycleActive := false
      acknowledge := none } }
    inputs := inputs
    awaiting := before.awaiting }

/-- Replaces the old sampled/control constructors by the exact observe,
mandatory consume-once and actual control relation. The response constructor
retains the old actual Platform.step and BusControl.cycleCompleted premises.
RESET is a terminal data-prefix outcome; no instruction retirement occurs. -/
inductive Step {World : Type} (platform : OperandBus.Platform World) :
    State World → Event → List BusAccess.Beat → State World → Prop where
  | arbitration (before after : State World) (event : RequestObservation.Event)
      (running : before.frame.bus.machine.mode = .running)
      (dataPhase : before.frame.phase = .data)
      (actual : RequestObservation.Step before event after) :
      Step platform before (.arbitration event) [] after
  | response (before : State World) (completed : BusControl.State) (world : World)
      (beat : BusAccess.Beat)
      (running : before.frame.bus.machine.mode = .running)
      (low : before.inputs.reset = false) (dataPhase : before.frame.phase = .data)
      (owner : before.frame.bus.machine.busOwner = .cpu)
      (actualResponse : platform.bus.step before.frame.world beat world)
      (cycle : BusControl.Step before.frame.bus before.inputs.hold
        .busCycleCompleted completed none) :
      Step platform before (.response beat) [beat] (responded platform before completed world)
  | reset (before : State World) (inputs : Inputs)
      (running : before.frame.bus.machine.mode = .running)
      (dataPhase : before.frame.phase = .data) (high : inputs.reset = true) :
      Step platform before (.reset inputs) [] (resetHeld before inputs)

inductive Steps {World : Type} (platform : OperandBus.Platform World) :
    State World → List Event → List BusAccess.Beat → State World → Prop where
  | refl (state : State World) : Steps platform state [] [] state
  | next {before middle after : State World} {event : Event} {events : List Event}
      {first rest : List BusAccess.Beat}
      (step : Step platform before event first middle)
      (history : Steps platform middle events rest after) :
      Steps platform before (event :: events) (first ++ rest) after

/-- External interface indexes exact initial/final frame and Inputs as the
old epoch did. The initial token is always unconsumed. Final metadata is
witnessed by actual history; it cannot be chosen as a successful CPU answer. -/
inductive Epoch {World : Type} (platform : OperandBus.Platform World)
    (before : ExecutionPhases.State World) (inputs : Inputs) :
    List Event → List BusAccess.Beat → ExecutionPhases.State World → Inputs → Prop where
  | actual (after : State World) (events : List Event) (beats : List BusAccess.Beat)
      (history : Steps platform (RequestObservation.initial before inputs) events beats after) :
      Epoch platform before inputs events beats after.frame after.inputs

def asInput {World : Type} (state : State World) : InputControl.State World :=
  { bus := state.frame.bus
    world := state.frame.world
    inputs := state.inputs
    previousReset := false
    phase := .boundary }

/-- This exports only the actual RESET-held prefix, never an unfinished
instruction as a successful boundary. InputControl.resetHeld sets the real
previousReset marker needed by the existing RESET release protocol. -/
inductive ResetExport {World : Type} : State World → InputControl.State World → Prop where
  | held (state : State World)
      (mode : state.frame.bus.machine.mode = .resetHeld) (high : state.inputs.reset = true) :
      ResetExport state (InputControl.resetHeld (asInput state) state.inputs)

theorem response_has_actual_device_effect {World : Type} {platform : OperandBus.Platform World}
    {before after : State World} {beat : BusAccess.Beat}
    (step : Step platform before (.response beat) [beat] after) :
    platform.bus.step before.frame.world beat after.frame.world := by
  cases step
  assumption

theorem response_has_actual_cycle_completion {World : Type} {platform : OperandBus.Platform World}
    {before after : State World} {beat : BusAccess.Beat}
    (step : Step platform before (.response beat) [beat] after) :
    ∃ completed, BusControl.Step before.frame.bus before.inputs.hold .busCycleCompleted completed none ∧
      after.frame.bus = ExecutionPhases.refreshed platform completed after.frame.world := by
  cases step
  exact ⟨_, by assumption, rfl⟩

theorem response_keeps_consumed_observation {World : Type} {platform : OperandBus.Platform World}
    {before after : State World} {beat : BusAccess.Beat}
    (step : Step platform before (.response beat) [beat] after) :
    after.inputs = before.inputs ∧ after.awaiting = before.awaiting := by
  cases step
  exact ⟨rfl, rfl⟩

theorem arbitration_preserves_actual_world {World : Type} {platform : OperandBus.Platform World}
    {before after : State World} {event : RequestObservation.Event}
    (step : Step platform before (.arbitration event) [] after) :
    after.frame.world = before.frame.world := by
  cases step
  exact RequestObservation.step_preserves_world (by assumption)

theorem sampled_request_cannot_skip_consumption {World : Type} (platform : OperandBus.Platform World)
    (before : State World) (inputs : Inputs) (after : State World) :
    ¬ Step platform (RequestObservation.sampled before inputs)
      (.arbitration (.control .busCycleStarted)) [] after := by
  intro step
  cases step
  exact RequestObservation.sample_cannot_start_cycle_without_consumption before inputs after (by assumption)

theorem consumed_request0_prevents_new_cpu_cycle {World : Type} (platform : OperandBus.Platform World)
    (before after : State World)
    (maximum : before.frame.bus.machine.configuration = .maximum)
    (unlocked : before.frame.bus.machine.locked = false)
    (noAck : before.frame.bus.acknowledge = none) (request : before.inputs.request0 = true) :
    ¬ Step platform
      (RequestObservation.consumed before (MandatoryRequestSampling.latch before.frame.bus before.inputs))
      (.arbitration (.control .busCycleStarted)) [] after := by
  intro step
  cases step
  exact RequestObservation.consumed_request0_cannot_start_cycle before after maximum unlocked noAck request
    (by assumption)

theorem reset_preserves_actual_effects {World : Type} (before : State World) (inputs : Inputs) :
    (resetHeld before inputs).frame.world = before.frame.world ∧
    (resetHeld before inputs).frame.bus.machine.arch = before.frame.bus.machine.arch ∧
    (resetHeld before inputs).frame.bus.pendingRequest0 = before.frame.bus.pendingRequest0 ∧
    (resetHeld before inputs).frame.bus.pendingRequest1 = before.frame.bus.pendingRequest1 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem held_prefix_cannot_execute_another_response {World : Type}
    (platform : OperandBus.Platform World) (before : State World) (inputs : Inputs)
    (beat : BusAccess.Beat) (after : State World) :
    ¬ Step platform (resetHeld before inputs) (.response beat) [beat] after := by
  intro step
  cases step
  have impossible : (resetHeld before inputs).frame.bus.machine.mode = .running := by assumption
  cases impossible

theorem actual_reset_exports_held_prefix {World : Type} (before : State World) (inputs : Inputs)
    (high : inputs.reset = true) :
    ResetExport (resetHeld before inputs)
      (InputControl.resetHeld (asInput (resetHeld before inputs)) inputs) :=
  ResetExport.held (resetHeld before inputs) rfl high

theorem reset_export_preserves_effects_and_release_marker {World : Type}
    {before : State World} {after : InputControl.State World} (exported : ResetExport before after) :
    after.world = before.frame.world ∧ after.bus.machine.arch = before.frame.bus.machine.arch ∧
    after.previousReset = true ∧ after.bus.machine.mode = .resetHeld := by
  cases exported
  exact ⟨rfl, rfl, rfl, rfl⟩

/- Still OPEN: replacing old EpochInput histories in each typed execution
family/REP with this Epoch plus InstructionEpoch retirement correspondence;
projection of successful traces (consumeMinimum is a silent bookkeeping step)
to the old Epoch interface; RESET held/release external arbitration timing;
physical pulse decoding; fetch/INTA and unfinished T1/Tw microclock models.
The response primitive remains generic: its legality for a particular parsed
instruction must come from the existing typed plan/actual primitive relation.
No arbitrary response is claimed to be that instruction's next legal beat.
Register-only EU execution remains outside this bus arbitration gate. -/

end RequestEpochInput
end SectorLisp.Intel8086

#print axioms SectorLisp.Intel8086.RequestEpochInput.response_has_actual_device_effect
#print axioms SectorLisp.Intel8086.RequestEpochInput.response_has_actual_cycle_completion
#print axioms SectorLisp.Intel8086.RequestEpochInput.response_keeps_consumed_observation
#print axioms SectorLisp.Intel8086.RequestEpochInput.arbitration_preserves_actual_world
#print axioms SectorLisp.Intel8086.RequestEpochInput.sampled_request_cannot_skip_consumption
#print axioms SectorLisp.Intel8086.RequestEpochInput.consumed_request0_prevents_new_cpu_cycle
#print axioms SectorLisp.Intel8086.RequestEpochInput.reset_preserves_actual_effects
#print axioms SectorLisp.Intel8086.RequestEpochInput.held_prefix_cannot_execute_another_response
#print axioms SectorLisp.Intel8086.RequestEpochInput.actual_reset_exports_held_prefix
#print axioms SectorLisp.Intel8086.RequestEpochInput.reset_export_preserves_effects_and_release_marker
