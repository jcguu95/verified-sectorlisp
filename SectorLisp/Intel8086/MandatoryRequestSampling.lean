import SectorLisp.Intel8086.EpochInput

namespace SectorLisp.Intel8086
namespace MandatoryRequestSampling

/-- These fields represent decoded external REQUEST pulses. They do not
represent the raw bidirectional RQ/GT pin level: grant and return/release
remain the existing separate BusControl events. Printed2-20/PDF43 describes
three distinct phases; a physical pulse decoder remains a separate obligation. -/
def latch (before : BusControl.State) (inputs : Inputs) : BusControl.State :=
  { before with
    pendingRequest0 := before.pendingRequest0 || inputs.request0
    pendingRequest1 := before.pendingRequest1 || inputs.request1 }

/-- Explicit observation-to-latch stage. No device response, CPU answer,
future trace or register/flags update is supplied. Minimum mode leaves the
request/grant state alone; its current HOLD guard remains in BusControl. -/
inductive Sample : BusControl.State → Inputs → BusControl.State → Prop where
  | minimum (before : BusControl.State) (inputs : Inputs)
      (mode : before.machine.configuration = .minimum) : Sample before inputs before
  | maximum (before : BusControl.State) (inputs : Inputs)
      (mode : before.machine.configuration = .maximum) : Sample before inputs (latch before inputs)

/-- Current request observations must already be represented in pending
before starting a new cycle or choosing a requester grant. Pending requests
from earlier pulses also remain significant in the original grantDecision. -/
def RequestsLatched (state : BusControl.State) (inputs : Inputs) : Prop :=
  state.machine.configuration = .maximum →
    (inputs.request0 = true → state.pendingRequest0 = true) ∧
    (inputs.request1 = true → state.pendingRequest1 = true)

def Guard (state : BusControl.State) (inputs : Inputs) : BusControl.Event → Prop
  | .busCycleStarted | .grantRequest0 | .grantRequest1 => RequestsLatched state inputs
  | _ => True

/-- Narrow candidate wrapper around the ACTUAL existing transition, not a
replacement bus model. Requests events remain available to satisfy the
latch obligation. Completed cycles, release and register-only EU work do
not acquire a new request gate. INTA is outside this data-epoch relation. -/
structure Control (before : BusControl.State) (inputs : Inputs)
    (event : BusControl.Event) (after : BusControl.State) : Prop where
  allowed : EpochInput.ControlEvent event
  matched : EpochInput.RequestsMatch inputs event
  actual : BusControl.Step before inputs.hold event after none
  sampled : Guard before inputs event

theorem maximum_sample_is_actual_request_event (before : BusControl.State) (inputs : Inputs)
    (maximum : before.machine.configuration = .maximum) (holdLow : inputs.hold = false) :
    BusControl.Step before inputs.hold (.requests inputs.request0 inputs.request1)
      (latch before inputs) none := by
  rw [holdLow]
  exact BusControl.Step.requests before inputs.request0 inputs.request1 maximum

theorem sample_preserves_machine {before after : BusControl.State} {inputs : Inputs}
    (sample : Sample before inputs after) : after.machine = before.machine := by
  cases sample <;> rfl

theorem sample_preserves_cycle_and_ack {before after : BusControl.State} {inputs : Inputs}
    (sample : Sample before inputs after) :
    after.cycleActive = before.cycleActive ∧ after.acknowledge = before.acknowledge := by
  cases sample <;> exact ⟨rfl, rfl⟩

theorem false_observation_never_clears_pending (before : BusControl.State) (inputs : Inputs)
    (request0 : inputs.request0 = false) (request1 : inputs.request1 = false) :
    (latch before inputs).pendingRequest0 = before.pendingRequest0 ∧
    (latch before inputs).pendingRequest1 = before.pendingRequest1 := by
  constructor <;> simp [latch, request0, request1]

theorem sample_has_current_requests {before after : BusControl.State} {inputs : Inputs}
    (sample : Sample before inputs after) : RequestsLatched after inputs := by
  cases sample
  · intro maximum
    have minimum : before.machine.configuration = .minimum := by assumption
    rw [minimum] at maximum
    cases maximum
  · intro maximum
    constructor <;> intro request <;> simp [latch, request]

/-- The relation-level counterexample is excluded once current observations
are latched. With an idle unlocked CPU and no INTA, a true current RQ/GT0
request forces a grant, contradicting the actual cycleStarted guard. -/
theorem current_request0_prevents_new_cycle {before after : BusControl.State} {inputs : Inputs}
    (maximum : before.machine.configuration = .maximum)
    (unlocked : before.machine.locked = false) (noAck : before.acknowledge = none)
    (request : inputs.request0 = true) : ¬ Control before inputs .busCycleStarted after := by
  intro control
  have pending : before.pendingRequest0 = true := (control.sampled maximum).1 request
  have actual := control.actual
  generalize holdIndex : inputs.hold = observedHold at actual
  cases actual
  have owner : before.machine.busOwner = .cpu := by assumption
  have idle : before.cycleActive = false := by assumption
  have noPending : BusControl.grantDecision before observedHold = none := by assumption
  have decision : BusControl.grantDecision before observedHold = some .requester0 := by
    simp [BusControl.grantDecision, owner, idle, noAck, unlocked, maximum, pending]
  rw [noPending] at decision
  cases decision

/-- Completing an already-started cycle has no new observation prerequisite:
requests arriving during the cycle must not prevent its completion. -/
theorem completed_cycle_has_no_added_gate (state : BusControl.State) (inputs : Inputs) :
    Guard state inputs .busCycleCompleted := True.intro

theorem release_has_no_added_gate (state : BusControl.State) (inputs : Inputs) :
    Guard state inputs .releaseRequest0 ∧ Guard state inputs .releaseRequest1 :=
  ⟨True.intro, True.intro⟩

/- Integration obligation: EpochInput/REP/MOV/STOS new-cycle and requester
control constructors must use Control rather than merely RequestsMatch.
After every externally decoded request pulse, insert Sample or prove the
same latch coherence before the next arbitration event. Grant/return keep
the existing ownership protocol; pulse classification/timing, complete
physical microclock and all instruction-family integration remain OPEN.
No claim that an arbitrary Boolean raw pin level is a request pulse is made.
Register-only EU execution must remain possible (printed2-21/PDF44). -/

end MandatoryRequestSampling
end SectorLisp.Intel8086

#print axioms SectorLisp.Intel8086.MandatoryRequestSampling.maximum_sample_is_actual_request_event
#print axioms SectorLisp.Intel8086.MandatoryRequestSampling.sample_preserves_machine
#print axioms SectorLisp.Intel8086.MandatoryRequestSampling.sample_preserves_cycle_and_ack
#print axioms SectorLisp.Intel8086.MandatoryRequestSampling.false_observation_never_clears_pending
#print axioms SectorLisp.Intel8086.MandatoryRequestSampling.sample_has_current_requests
#print axioms SectorLisp.Intel8086.MandatoryRequestSampling.current_request0_prevents_new_cycle
#print axioms SectorLisp.Intel8086.MandatoryRequestSampling.completed_cycle_has_no_added_gate
#print axioms SectorLisp.Intel8086.MandatoryRequestSampling.release_has_no_added_gate
