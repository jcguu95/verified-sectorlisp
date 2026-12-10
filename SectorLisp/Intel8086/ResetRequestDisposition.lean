import SectorLisp.Intel8086.RequestResetControl

namespace SectorLisp.Intel8086
namespace ResetRequestDisposition

/-- PDF52/printed2-29 Table2-4 does NOT specify RQ/GT pending latches or
request-pulse retention across RESET. These are explicit alternative source
profiles, not a uniquely established hardware behavior. Immutable historical
observations remain evidence under either choice. -/
inductive Profile where
  | discardDeferred | retainEligibleDeferred
  deriving DecidableEq, Repr

structure State (World : Type) where
  profile : Profile
  released : RequestResetControl.Released World
  remaining : List RequestResetControl.Observation

def initial {World : Type} (profile : Profile) (released : RequestResetControl.Released World) : State World :=
  ⟨profile, released, released.deferred⟩

/-- Minimum mode has an actual HOLD input; in maximum mode those pins are
RQ/GT, not HOLD. This explicit multiplexing refinement does not assume that
an arbitrary stored Inputs.hold Boolean was false. -/
def effectiveHold (bus : BusControl.State) (inputs : Inputs) : Bool :=
  match bus.machine.configuration with
  | .minimum => inputs.hold
  | .maximum => false

def latchObservation (bus : BusControl.State) (observation : RequestResetControl.Observation) : BusControl.State :=
  { bus with
    pendingRequest0 := bus.pendingRequest0 || observation.inputs.request0
    pendingRequest1 := bus.pendingRequest1 || observation.inputs.request1 }

def discard {World : Type} (before : State World) : State World := { before with remaining := [] }

def ignored {World : Type} (before : State World) (rest : List RequestResetControl.Observation) : State World :=
  { before with remaining := rest }

def latched {World : Type} (before : State World) (observation : RequestResetControl.Observation)
    (rest : List RequestResetControl.Observation) : State World :=
  let current := before.released.input
  let afterInput := { current with bus := latchObservation current.bus observation }
  { before with released := { before.released with input := afterInput }, remaining := rest }

inductive Event where
  | unspecifiedDiscard
  | retained (observation : RequestResetControl.Observation)
  | ignoredMinimum (observation : RequestResetControl.Observation)

/-- These steps occur at the ACTUAL released-state time and preserve its
current Inputs, NMI, machine and device World. The historical observation
only supplies request pulse values. It is never re-sampled as a fresh input.
A retained maximum observation is consumed exactly once by popping its head;
its original audit record stays immutable in released.deferred. -/
inductive Step {World : Type} : State World → Event → State World → Prop where
  | unspecifiedDiscard (before : State World)
      (choice : before.profile = .discardDeferred) :
      Step before .unspecifiedDiscard (discard before)
  | retained (before : State World) (observation : RequestResetControl.Observation)
      (rest : List RequestResetControl.Observation)
      (choice : before.profile = .retainEligibleDeferred)
      (head : before.remaining = observation :: rest)
      (observedMaximum : observation.configuration = .maximum)
      (actualMaximum : before.released.input.bus.machine.configuration = .maximum)
      (canOperate : InputControl.CanOperate before.released.input) :
      Step before (.retained observation) (latched before observation rest)
  | ignoredMinimum (before : State World) (observation : RequestResetControl.Observation)
      (rest : List RequestResetControl.Observation)
      (choice : before.profile = .retainEligibleDeferred)
      (head : before.remaining = observation :: rest)
      (observedMinimum : observation.configuration = .minimum) :
      Step before (.ignoredMinimum observation) (ignored before rest)

inductive Steps {World : Type} : State World → List Event → State World → Prop where
  | refl (state : State World) : Steps state [] state
  | next {before middle after : State World} {event : Event} {events : List Event}
      (step : Step before event middle) (rest : Steps middle events after) :
      Steps before (event :: events) after

/-- Export preserves the complete audit and abandoned origin separately from
the operative ordinary Boundary. The current post-release low input remains
unconsumed awaiting=true until its own real RequestObservation transition.
No old true observation is copied into that input or a fresh initial token. -/
structure Exported (World : Type) where
  boundary : RequestRunControl.Ordinary World
  audit : List RequestResetControl.Observation
  abandoned : RequestResetControl.Origin World
  profile : Profile

def exported {World : Type} (state : State World) : Exported World :=
  { boundary := ⟨state.released.input, state.released.awaiting⟩
    audit := state.released.deferred
    abandoned := state.released.abandoned
    profile := state.profile }

inductive Export {World : Type} : State World → Exported World → Prop where
  | drained (state : State World) (complete : state.remaining = []) : Export state (exported state)

theorem retained_latch_is_actual_current_time_step {World : Type}
    (before : State World) (observation : RequestResetControl.Observation)
    (maximum : before.released.input.bus.machine.configuration = .maximum) :
    BusControl.Step before.released.input.bus
      (effectiveHold before.released.input.bus before.released.input.inputs)
      (.requests observation.inputs.request0 observation.inputs.request1)
      (latchObservation before.released.input.bus observation) none := by
  rw [effectiveHold, maximum]
  exact BusControl.Step.requests before.released.input.bus
    observation.inputs.request0 observation.inputs.request1 maximum

theorem retained_latch_does_not_replay_current_inputs_or_nmi {World : Type}
    (before : State World) (observation : RequestResetControl.Observation)
    (rest : List RequestResetControl.Observation) :
    (latched before observation rest).released.input.inputs = before.released.input.inputs ∧
    (latched before observation rest).released.input.bus.machine = before.released.input.bus.machine ∧
    (latched before observation rest).released.awaiting = before.released.awaiting := ⟨rfl, rfl, rfl⟩

theorem retained_head_is_consumed_once {World : Type} (before : State World)
    (observation : RequestResetControl.Observation) (rest : List RequestResetControl.Observation) :
    (latched before observation rest).remaining = rest ∧
    (latched before observation rest).released.deferred = before.released.deferred := ⟨rfl, rfl⟩

theorem false_observation_does_not_clear_actual_pending {World : Type}
    (before : State World) (observation : RequestResetControl.Observation)
    (rest : List RequestResetControl.Observation)
    (request0 : observation.inputs.request0 = false) (request1 : observation.inputs.request1 = false) :
    (latched before observation rest).released.input.bus.pendingRequest0 = before.released.input.bus.pendingRequest0 ∧
    (latched before observation rest).released.input.bus.pendingRequest1 = before.released.input.bus.pendingRequest1 := by
  constructor <;> simp [latched, latchObservation, request0, request1]

theorem step_preserves_real_world_and_memory {World : Type} {before after : State World} {event : Event}
    (step : Step before event after) :
    after.released.input.world = before.released.input.world ∧
    after.released.input.bus.machine.arch.memory = before.released.input.bus.machine.arch.memory ∧
    after.released.deferred = before.released.deferred := by
  cases step <;> exact ⟨rfl, rfl, rfl⟩

theorem unspecified_discard_is_not_cpu_pending_clear {World : Type} (before : State World) :
    (discard before).released.input = before.released.input ∧
    (discard before).released.deferred = before.released.deferred := ⟨rfl, rfl⟩

theorem drained_export_keeps_actual_state_and_audit {World : Type}
    {before : State World} {after : Exported World} (exportedProof : Export before after) :
    after.boundary.input = before.released.input ∧ after.boundary.awaiting = before.released.awaiting ∧
    after.audit = before.released.deferred ∧ after.abandoned = before.released.abandoned := by
  cases exportedProof
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem discard_profile_has_actual_metadata_trace_and_export {World : Type}
    (released : RequestResetControl.Released World) :
    Steps (initial .discardDeferred released) [.unspecifiedDiscard]
      (discard (initial .discardDeferred released)) ∧
    Export (discard (initial .discardDeferred released))
      (exported (discard (initial .discardDeferred released))) :=
  ⟨Steps.next (Step.unspecifiedDiscard _ rfl) (Steps.refl _), Export.drained _ rfl⟩

theorem retained_singleton_has_actual_trace_and_export {World : Type}
    (released : RequestResetControl.Released World) (observation : RequestResetControl.Observation)
    (queue : released.deferred = [observation]) (observedMaximum : observation.configuration = .maximum)
    (actualMaximum : released.input.bus.machine.configuration = .maximum)
    (canOperate : InputControl.CanOperate released.input) :
    Steps (initial .retainEligibleDeferred released) [.retained observation]
      (latched (initial .retainEligibleDeferred released) observation []) ∧
    Export (latched (initial .retainEligibleDeferred released) observation [])
      (exported (latched (initial .retainEligibleDeferred released) observation [])) := by
  have head : (initial .retainEligibleDeferred released).remaining = observation :: [] := queue
  have step := Step.retained (initial .retainEligibleDeferred released) observation []
    rfl head observedMaximum actualMaximum canOperate
  exact ⟨Steps.next step (Steps.refl _), Export.drained _ rfl⟩

/- Exact manual scope: RESET/RESET release never wait for these profiles or
queues. Source profiles are alternatives compatible with omitted reset
request-state specification; neither is a proof of physical silicon behavior.
Changing post-reset configuration is unspecified: a retained maximum pulse
cannot be latched while actual mode is minimum. That mismatch remains OPEN
rather than silently rewriting mode or interpreting minimum HOLD as RQ/GT.
The ordinary Boundary's current low observation is consumed separately;
immutable audit is not operative debt after export. Full clock/fetch/INTA/
entry, physical pulse decoding and external device reset effects remain OPEN.
All initial states here must come from actual RequestResetControl release,
not freely chosen expected-after machines. No CPU/MMIO auto-clearing occurs. -/

end ResetRequestDisposition
end SectorLisp.Intel8086

#print axioms SectorLisp.Intel8086.ResetRequestDisposition.retained_latch_is_actual_current_time_step
#print axioms SectorLisp.Intel8086.ResetRequestDisposition.retained_latch_does_not_replay_current_inputs_or_nmi
#print axioms SectorLisp.Intel8086.ResetRequestDisposition.retained_head_is_consumed_once
#print axioms SectorLisp.Intel8086.ResetRequestDisposition.false_observation_does_not_clear_actual_pending
#print axioms SectorLisp.Intel8086.ResetRequestDisposition.step_preserves_real_world_and_memory
#print axioms SectorLisp.Intel8086.ResetRequestDisposition.unspecified_discard_is_not_cpu_pending_clear
#print axioms SectorLisp.Intel8086.ResetRequestDisposition.drained_export_keeps_actual_state_and_audit
#print axioms SectorLisp.Intel8086.ResetRequestDisposition.discard_profile_has_actual_metadata_trace_and_export
#print axioms SectorLisp.Intel8086.ResetRequestDisposition.retained_singleton_has_actual_trace_and_export
