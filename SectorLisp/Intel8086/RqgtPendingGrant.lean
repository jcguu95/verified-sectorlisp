import SectorLisp.Intel8086.EpochInput

namespace SectorLisp.Intel8086.RqgtPendingGrantCounterexample

def zeroMemory : Memory := fun _ => 0

def machine : Machine :=
  { arch := resetArchitectural zeroMemory (fun _ => 0)
    mode := .running
    configuration := .maximum
    prefetch := ⟨[], 0⟩
    queueOperation := .none
    pending := ⟨none, false, false⟩
    recognition := ⟨false, false, false⟩
    previousNmiLevel := false
    busOwner := .cpu
    locked := false }

def idle : BusControl.State :=
  { machine := machine
    cycleActive := false
    acknowledge := none
    pendingRequest0 := false
    pendingRequest1 := false }

def quietInputs : Inputs := ⟨false, false, false, false, false, false, false⟩
def requestInputs : Inputs := ⟨false, false, false, false, false, true, false⟩

def beforeFrame : ExecutionPhases.State Memory :=
  { phase := .data, bus := idle, world := zeroMemory }

def sampledFrame : ExecutionPhases.State Memory :=
  EpochInput.sampleFrame beforeFrame requestInputs

def startedFrame : ExecutionPhases.State Memory :=
  { sampledFrame with bus := { sampledFrame.bus with cycleActive := true } }

def latched : BusControl.State :=
  { sampledFrame.bus with pendingRequest0 := true, pendingRequest1 := false }

/-- The external observation is present, but this current sample operation
only updates NMI history, not the request/grant pending latch. -/
theorem observed_request_without_pending_latch :
    requestInputs.request0 = true ∧ sampledFrame.bus.pendingRequest0 = false := ⟨rfl, rfl⟩

theorem current_sample_has_no_pending_grant :
    BusControl.grantDecision sampledFrame.bus requestInputs.hold = none := rfl

/-- This uses the NEW cycleStarted noPendingGrant premise, not the old
HOLD counterexample constructor. No response or success is assumed. -/
theorem guarded_cycle_starts_before_request_latch :
    BusControl.Step sampledFrame.bus requestInputs.hold .busCycleStarted startedFrame.bus none :=
  BusControl.Step.cycleStarted sampledFrame.bus requestInputs.hold rfl rfl
    current_sample_has_no_pending_grant

/-- The exact current input is used throughout the epoch. The .requests
control event is absent; there is no invented independent HOLD parameter. -/
theorem exact_sample_epoch_starts_without_requests_event :
    EpochInput.Steps OperandBus.ramPlatform beforeFrame quietInputs
      [.sampled requestInputs, .control .busCycleStarted] [] startedFrame requestInputs := by
  apply EpochInput.Steps.sampled beforeFrame startedFrame quietInputs requestInputs requestInputs
    [.control .busCycleStarted] [] rfl rfl rfl
  exact EpochInput.Steps.control sampledFrame startedFrame startedFrame requestInputs requestInputs
    .busCycleStarted [] [] rfl rfl True.intro True.intro
    guarded_cycle_starts_before_request_latch rfl rfl
    (EpochInput.Steps.refl startedFrame requestInputs rfl)

/-- Alternatively, the same observed pulse can be latched by the optional
requests event. False later levels must not erase this pending request. -/
theorem same_current_request_can_be_latched :
    BusControl.Step sampledFrame.bus requestInputs.hold (.requests true false) latched none :=
  BusControl.Step.requests sampledFrame.bus true false rfl

theorem same_current_request_matches_optional_event :
    EpochInput.RequestsMatch requestInputs (.requests true false) := ⟨rfl, rfl⟩

theorem latching_creates_actual_pending_requester0 :
    BusControl.grantDecision latched requestInputs.hold = some .requester0 := rfl

/-- This is a relation-level coherence counterexample only. Printed2-20,
PDF43 states request/grant/release is a three-phase pulse protocol. An
external physical pulse-to-observation interpretation remains necessary;
a high Boolean level alone is not a proof of a silicon timing violation.
Printed2-21,PDF44 expressly allows EU work until bus access or queue empty.
Therefore no blanket gate on register-only EU execution follows here. -/
theorem optional_latch_changes_grant_outcome_for_same_observation :
    BusControl.grantDecision sampledFrame.bus requestInputs.hold = none ∧
    BusControl.grantDecision latched requestInputs.hold = some .requester0 ∧
    BusControl.Step sampledFrame.bus requestInputs.hold .busCycleStarted startedFrame.bus none :=
  ⟨current_sample_has_no_pending_grant, latching_creates_actual_pending_requester0,
    guarded_cycle_starts_before_request_latch⟩

end SectorLisp.Intel8086.RqgtPendingGrantCounterexample

#print axioms SectorLisp.Intel8086.RqgtPendingGrantCounterexample.observed_request_without_pending_latch
#print axioms SectorLisp.Intel8086.RqgtPendingGrantCounterexample.guarded_cycle_starts_before_request_latch
#print axioms SectorLisp.Intel8086.RqgtPendingGrantCounterexample.exact_sample_epoch_starts_without_requests_event
#print axioms SectorLisp.Intel8086.RqgtPendingGrantCounterexample.same_current_request_can_be_latched
#print axioms SectorLisp.Intel8086.RqgtPendingGrantCounterexample.latching_creates_actual_pending_requester0
#print axioms SectorLisp.Intel8086.RqgtPendingGrantCounterexample.optional_latch_changes_grant_outcome_for_same_observation
