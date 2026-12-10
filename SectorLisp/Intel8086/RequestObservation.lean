import SectorLisp.Intel8086.MandatoryRequestSampling

namespace SectorLisp.Intel8086
namespace RequestObservation

/-- Administrative observation token backed by Step/Steps, not a CPU flag.
Initial always has an unconsumed observation. A fresh observation cannot
overwrite an unconsumed pulse; only actual maximum requests
or minimum-mode consumption may clear it. Grant/return never create another
copy of a previously consumed pulse. -/
structure State (World : Type) where
  frame : ExecutionPhases.State World
  inputs : Inputs
  awaiting : Bool

def initial {World : Type} (frame : ExecutionPhases.State World) (inputs : Inputs) : State World :=
  ⟨frame, inputs, true⟩

def sampled {World : Type} (before : State World) (inputs : Inputs) : State World :=
  ⟨EpochInput.sampleFrame before.frame inputs, inputs, true⟩

def consumed {World : Type} (before : State World) (bus : BusControl.State) : State World :=
  ⟨{ before.frame with bus := bus }, before.inputs, false⟩

def controlled {World : Type} (before : State World) (bus : BusControl.State) : State World :=
  ⟨{ before.frame with bus := bus }, before.inputs, before.awaiting⟩

def Ready {World : Type} (before : State World) : BusControl.Event → Prop
  | .busCycleStarted | .grantRequest0 | .grantRequest1 => before.awaiting = false
  | _ => True

def ExternalControl : BusControl.Event → Prop
  | .busCycleStarted | .grantDma | .grantRequest0 | .grantRequest1
    | .releaseDma | .releaseRequest0 | .releaseRequest1 => True
  | _ => False

inductive Event where
  | observed (inputs : Inputs)
  | consumedMaximum (request0 request1 : Bool)
  | consumedMinimum
  | control (event : BusControl.Event)

/-- Each observed input carries decoded fresh REQUEST pulses, rather than
raw bidirectional pin levels. Physical pulse classification is OPEN. These
constructors retain exact NMI sampleFrame and actual BusControl transitions.
No response, world change, register retirement or device availability occurs
in this arbitration-only relation. -/
inductive Step {World : Type} : State World → Event → State World → Prop where
  | observed (before : State World) (inputs : Inputs)
      (low : before.inputs.reset = false) (nextLow : inputs.reset = false)
      (previousConsumed : before.awaiting = false)
      (dataPhase : before.frame.phase = .data) :
      Step before (.observed inputs) (sampled before inputs)
  | maximum (before : State World)
      (maximum : before.frame.bus.machine.configuration = .maximum)
      (low : before.inputs.reset = false) (holdLow : before.inputs.hold = false)
      (unconsumed : before.awaiting = true) :
      Step before (.consumedMaximum before.inputs.request0 before.inputs.request1)
        (consumed before (MandatoryRequestSampling.latch before.frame.bus before.inputs))
  | minimum (before : State World)
      (minimum : before.frame.bus.machine.configuration = .minimum)
      (low : before.inputs.reset = false) (unconsumed : before.awaiting = true) :
      Step before .consumedMinimum (consumed before before.frame.bus)
  | control (before : State World) (bus : BusControl.State) (event : BusControl.Event)
      (low : before.inputs.reset = false) (allowed : ExternalControl event)
      (ready : Ready before event)
      (actual : BusControl.Step before.frame.bus before.inputs.hold event bus none) :
      Step before (.control event) (controlled before bus)

inductive Steps {World : Type} : State World → List Event → State World → Prop where
  | refl (state : State World) : Steps state [] state
  | next {before middle after : State World} {event : Event} {events : List Event}
      (step : Step before event middle) (rest : Steps middle events after) :
      Steps before (event :: events) after

/-- The mandatory maximum consumption is the original real requests event,
with unchanged CPU/world and exact current request values. -/
theorem maximum_consumption_is_actual {World : Type} (before : State World)
    (maximum : before.frame.bus.machine.configuration = .maximum)
    (holdLow : before.inputs.hold = false) :
    BusControl.Step before.frame.bus before.inputs.hold
      (.requests before.inputs.request0 before.inputs.request1)
      (consumed before (MandatoryRequestSampling.latch before.frame.bus before.inputs)).frame.bus none :=
  MandatoryRequestSampling.maximum_sample_is_actual_request_event _ _ maximum holdLow

theorem initial_cannot_start_cycle {World : Type}
    (frame : ExecutionPhases.State World) (inputs : Inputs) (after : State World) :
    ¬ Step (initial frame inputs) (.control .busCycleStarted) after := by
  intro step
  cases step
  have impossible : (initial frame inputs).awaiting = false := by assumption
  cases impossible

theorem sample_cannot_start_cycle_without_consumption {World : Type}
    (before : State World) (inputs : Inputs) (after : State World) :
    ¬ Step (sampled before inputs) (.control .busCycleStarted) after := by
  intro step
  cases step
  have impossible : (sampled before inputs).awaiting = false := by assumption
  cases impossible

theorem control_has_actual_transition {World : Type}
    {before after : State World} {event : BusControl.Event}
    (step : Step before (.control event) after) :
    BusControl.Step before.frame.bus before.inputs.hold event after.frame.bus none := by
  cases step
  assumption

/-- After the mandatory latch, an observed RQ/GT0 request blocks a new
CPU cycle through the original actual noPendingGrant guard. -/
theorem consumed_request0_cannot_start_cycle {World : Type}
    (before : State World) (after : State World)
    (maximum : before.frame.bus.machine.configuration = .maximum)
    (unlocked : before.frame.bus.machine.locked = false)
    (noAck : before.frame.bus.acknowledge = none)
    (request : before.inputs.request0 = true) :
    ¬ Step (consumed before (MandatoryRequestSampling.latch before.frame.bus before.inputs))
      (.control .busCycleStarted) after := by
  intro step
  have coherence := MandatoryRequestSampling.sample_has_current_requests
    (MandatoryRequestSampling.Sample.maximum before.frame.bus before.inputs maximum)
  have actual := control_has_actual_transition step
  have guarded : MandatoryRequestSampling.Control
      (MandatoryRequestSampling.latch before.frame.bus before.inputs) before.inputs
      .busCycleStarted after.frame.bus :=
    ⟨True.intro, True.intro, actual, coherence⟩
  have sample := MandatoryRequestSampling.Sample.maximum before.frame.bus before.inputs maximum
  have sameMachine := MandatoryRequestSampling.sample_preserves_machine sample
  have sameCycleAck := MandatoryRequestSampling.sample_preserves_cycle_and_ack sample
  have latchedMaximum :
      (MandatoryRequestSampling.latch before.frame.bus before.inputs).machine.configuration = .maximum := by
    rw [sameMachine]
    exact maximum
  have latchedUnlocked :
      (MandatoryRequestSampling.latch before.frame.bus before.inputs).machine.locked = false := by
    rw [sameMachine]
    exact unlocked
  have latchedNoAck :
      (MandatoryRequestSampling.latch before.frame.bus before.inputs).acknowledge = none := by
    rw [sameCycleAck.2]
    exact noAck
  exact MandatoryRequestSampling.current_request0_prevents_new_cycle
    (before := MandatoryRequestSampling.latch before.frame.bus before.inputs)
    latchedMaximum latchedUnlocked latchedNoAck request guarded

/-- Grant/return do not demand re-latching the still-visible LAST input.
The original BusControl transition continues to check ownership, priority,
LOCK and pending requests. A fresh .observed event sets awaiting again. -/
theorem control_does_not_reissue_consumed_observation {World : Type}
    (before : State World) (bus : BusControl.State) (event : BusControl.Event)
    (low : before.inputs.reset = false) (allowed : ExternalControl event)
    (consumedAlready : before.awaiting = false)
    (actual : BusControl.Step before.frame.bus before.inputs.hold event bus none) :
    Step before (.control event) (controlled before bus) ∧
      (controlled before bus).awaiting = false := by
  have ready : Ready before event := by
    cases event <;> first | exact consumedAlready | exact True.intro
  exact ⟨Step.control before bus event low allowed ready actual, consumedAlready⟩

theorem false_consumption_preserves_pending {World : Type} (before : State World)
    (request0 : before.inputs.request0 = false) (request1 : before.inputs.request1 = false) :
    (consumed before (MandatoryRequestSampling.latch before.frame.bus before.inputs)).frame.bus.pendingRequest0 =
      before.frame.bus.pendingRequest0 ∧
    (consumed before (MandatoryRequestSampling.latch before.frame.bus before.inputs)).frame.bus.pendingRequest1 =
      before.frame.bus.pendingRequest1 :=
  MandatoryRequestSampling.false_observation_never_clears_pending _ _ request0 request1

theorem cycle_completion_not_waiting_for_sampling {World : Type} (state : State World) :
    Ready state .busCycleCompleted := True.intro

theorem step_preserves_world {World : Type} {before after : State World} {event : Event}
    (step : Step before event after) : after.frame.world = before.frame.world := by
  cases step <;> rfl

/- Integration remains OPEN: data-response completion must be composed with
existing actual platform response/BusControl.cycleCompleted, and all traces
must start from initial rather than accepting a free awaiting=false state.
New decoded request samples must traverse mandatory maximum consumption
before new-cycle/requester-grant control; existing cycle completion and
register-only EU execution do not receive this administrative gate. Actual
pulse timing/return-pulse classification and full microclock remain OPEN. -/

end RequestObservation
end SectorLisp.Intel8086

#print axioms SectorLisp.Intel8086.RequestObservation.maximum_consumption_is_actual
#print axioms SectorLisp.Intel8086.RequestObservation.initial_cannot_start_cycle
#print axioms SectorLisp.Intel8086.RequestObservation.sample_cannot_start_cycle_without_consumption
#print axioms SectorLisp.Intel8086.RequestObservation.control_has_actual_transition
#print axioms SectorLisp.Intel8086.RequestObservation.consumed_request0_cannot_start_cycle
#print axioms SectorLisp.Intel8086.RequestObservation.control_does_not_reissue_consumed_observation
#print axioms SectorLisp.Intel8086.RequestObservation.false_consumption_preserves_pending
#print axioms SectorLisp.Intel8086.RequestObservation.cycle_completion_not_waiting_for_sampling
#print axioms SectorLisp.Intel8086.RequestObservation.step_preserves_world
