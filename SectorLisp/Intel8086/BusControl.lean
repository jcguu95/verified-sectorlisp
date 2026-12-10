import SectorLisp.Intel8086.State
import SectorLisp.Intel8086.InterruptControl

namespace SectorLisp.Intel8086
namespace BusControl

/-- Arbitration state for Intel1979 printed2-17..21,2-24. Requests on RQ/GT
are latched pulses; minimum-mode HOLD remains a current external level.
cycleActive records a real unfinished bus cycle, not a guessed CPU delay. -/
structure State where
  machine : Machine
  cycleActive : Bool
  acknowledge : Option InterruptControl.AcknowledgePhase
  pendingRequest0 : Bool
  pendingRequest1 : Bool

def grantDecision (state : State) (hold : Bool) : Option BusOwner :=
  if state.machine.busOwner != .cpu || state.cycleActive ||
      state.acknowledge.isSome || state.machine.locked then none
  else match state.machine.configuration with
    | .minimum => if hold then some .dma else none
    | .maximum => if state.pendingRequest0 then some .requester0
      else if state.pendingRequest1 then some .requester1 else none

def withOwner (state : State) (owner : BusOwner) : State :=
  { state with machine := { state.machine with busOwner := owner } }

def grantRequest0 (state : State) : State :=
  { withOwner state .requester0 with pendingRequest0 := false }

def grantRequest1 (state : State) : State :=
  { withOwner state .requester1 with pendingRequest1 := false }

inductive Event where
  | requests (request0 request1 : Bool)
  | grantDma
  | grantRequest0
  | grantRequest1
  | releaseDma
  | releaseRequest0
  | releaseRequest1
  | busCycleStarted
  | busCycleCompleted
  | acknowledgeStarted
  | acknowledgeFirst
  | acknowledgeSecond (vector : Byte)

/-- The second INTA event supplies the actual type byte. No interrupt type
is fabricated from an application outcome. Bus-cycle clocks and device
memory effects belong to the bus-transfer relation, not arbitration alone. -/
inductive Step : State → Bool → Event → State → Option InterruptControl.Cause → Prop where
  | requests (state : State) (request0 request1 : Bool)
      (maximum : state.machine.configuration = .maximum) :
      Step state false (.requests request0 request1)
        { state with
          pendingRequest0 := state.pendingRequest0 || request0
          pendingRequest1 := state.pendingRequest1 || request1 } none
  | grantDma (state : State) (hold : Bool)
      (decision : grantDecision state hold = some .dma) :
      Step state hold .grantDma (withOwner state .dma) none
  | grant0 (state : State) (hold : Bool)
      (decision : grantDecision state hold = some .requester0) :
      Step state hold .grantRequest0 (grantRequest0 state) none
  | grant1 (state : State) (hold : Bool)
      (decision : grantDecision state hold = some .requester1) :
      Step state hold .grantRequest1 (grantRequest1 state) none
  | releaseDma (state : State)
      (owner : state.machine.busOwner = .dma)
      (minimum : state.machine.configuration = .minimum) :
      Step state false .releaseDma (withOwner state .cpu) none
  | release0 (state : State)
      (owner : state.machine.busOwner = .requester0)
      (maximum : state.machine.configuration = .maximum) :
      Step state false .releaseRequest0 (withOwner state .cpu) none
  | release1 (state : State)
      (owner : state.machine.busOwner = .requester1)
      (maximum : state.machine.configuration = .maximum) :
      Step state false .releaseRequest1 (withOwner state .cpu) none
  | cycleStarted (state : State) (hold : Bool)
      (owner : state.machine.busOwner = .cpu) (idle : state.cycleActive = false)
      (noPendingGrant : grantDecision state hold = none) :
      Step state hold .busCycleStarted { state with cycleActive := true } none
  | cycleCompleted (state : State) (hold : Bool)
      (active : state.cycleActive = true) :
      Step state hold .busCycleCompleted { state with cycleActive := false } none
  | acknowledgeStarted (state : State) (hold : Bool)
      (owner : state.machine.busOwner = .cpu) (idle : state.cycleActive = false)
      (notAcknowledging : state.acknowledge = none) :
      Step state hold .acknowledgeStarted { state with acknowledge := some .first } none
  | acknowledgeFirst (state : State) (hold : Bool)
      (phase : state.acknowledge = some .first) :
      Step state hold .acknowledgeFirst { state with acknowledge := some .second } none
  | acknowledgeSecond (state : State) (hold : Bool) (vector : Byte)
      (phase : state.acknowledge = some .second) :
      Step state hold (.acknowledgeSecond vector) { state with acknowledge := none }
        (some (.maskable vector))

theorem locked_no_grant (state : State) (hold : Bool)
    (locked : state.machine.locked = true) : grantDecision state hold = none := by
  simp [grantDecision, locked]

theorem unfinished_cycle_no_grant (state : State) (hold : Bool)
    (active : state.cycleActive = true) : grantDecision state hold = none := by
  simp [grantDecision, active]

theorem two_inta_no_grant (state : State) (hold : Bool)
    (phase : InterruptControl.AcknowledgePhase) (active : state.acknowledge = some phase) :
    grantDecision state hold = none := by
  simp [grantDecision, active]

theorem requester1_not_preempted (state : State) (hold : Bool)
    (owner : state.machine.busOwner = .requester1) : grantDecision state hold = none := by
  simp [grantDecision, owner]

theorem simultaneous_request_priority (state : State) (hold : Bool)
    (cpu : state.machine.busOwner = .cpu) (idle : state.cycleActive = false)
    (notAcknowledging : state.acknowledge = none) (unlocked : state.machine.locked = false)
    (maximum : state.machine.configuration = .maximum)
    (request0 : state.pendingRequest0 = true) (request1 : state.pendingRequest1 = true) :
    grantDecision state hold = some .requester0 := by
  simp [grantDecision, cpu, idle, notAcknowledging, unlocked, maximum, request0]

/-- Grants remain possible while halted; arbitration never rewrites the CPU
architecture, execution mode or already prefetched bytes. -/
theorem step_preserves_execution {before after : State} {hold : Bool} {event : Event}
    {cause : Option InterruptControl.Cause} (step : Step before hold event after cause) :
    after.machine.arch = before.machine.arch ∧
    after.machine.mode = before.machine.mode ∧
    after.machine.prefetch = before.machine.prefetch := by
  cases step <;> exact ⟨rfl, rfl, rfl⟩

end BusControl
end SectorLisp.Intel8086

#print axioms SectorLisp.Intel8086.BusControl.locked_no_grant
#print axioms SectorLisp.Intel8086.BusControl.unfinished_cycle_no_grant
#print axioms SectorLisp.Intel8086.BusControl.two_inta_no_grant
#print axioms SectorLisp.Intel8086.BusControl.requester1_not_preempted
#print axioms SectorLisp.Intel8086.BusControl.simultaneous_request_priority
#print axioms SectorLisp.Intel8086.BusControl.step_preserves_execution


namespace SectorLisp.Intel8086.BusCycleGuardFacts

theorem cycle_started_has_no_pending_grant {before after : BusControl.State}
    {hold : Bool} {cause : Option InterruptControl.Cause}
    (step : BusControl.Step before hold .busCycleStarted after cause) :
    BusControl.grantDecision before hold = none := by
  cases step with
  | cycleStarted _ _ _ noPendingGrant => exact noPendingGrant

theorem pending_grant_excludes_new_cycle {before after : BusControl.State}
    {hold : Bool} {cause : Option InterruptControl.Cause} {owner : BusOwner}
    (grant : BusControl.grantDecision before hold = some owner) :
    ¬ BusControl.Step before hold .busCycleStarted after cause := by
  intro step
  have absent := cycle_started_has_no_pending_grant step
  rw [grant] at absent
  cases absent

end SectorLisp.Intel8086.BusCycleGuardFacts
#print axioms SectorLisp.Intel8086.BusCycleGuardFacts.cycle_started_has_no_pending_grant
#print axioms SectorLisp.Intel8086.BusCycleGuardFacts.pending_grant_excludes_new_cycle
