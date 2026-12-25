import SectorLisp.Intel8086.InputControl
import SectorLisp.Intel8086.RepeatControl

namespace SectorLisp.Intel8086
namespace RunControl

/-- A dispatcher over actual controller states. There is no application
result, desired final machine, or successful-execution oracle in this state. -/
inductive GlobalState (World : Type) where
  | ordinary (state : InputControl.State World)
  | repeating (state : RepeatControl.State World)

inductive Event where
  | ordinary (event : InputControl.Event)
  | repeatStarted (fetch : List PrefetchBus.Event)
  | repeating (event : RepeatControl.Event)
  | exported

/-- Dispatch preserves the exact outer bus state, world and current pins.
REP start uses a real parse via RepeatControl.Start; ordinary instruction
execution uses InputControl's actual-prior-bus InstructionEpoch. Export is
possible only for completed REP, an actually ready handler, or held RESET.
Unfinished REP is never interpreted as an identity instruction. -/
inductive Step {World : Type} (environment : InterruptLifecycle.Environment World)
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile) :
    GlobalState World → Event → GlobalState World → Prop where
  | ordinary (before after : InputControl.State World) (event : InputControl.Event)
      (execution : InputControl.Step environment profiles haltProfile waitProfile before event after) :
      Step environment profiles haltProfile waitProfile (.ordinary before) (.ordinary event) (.ordinary after)
  | repeatStarted (before : InputControl.State World) (after : RepeatControl.State World)
      (fetch : List PrefetchBus.Event) (canOperate : InputControl.CanOperate before)
      (boundary : before.phase = .boundary)
      (execution : RepeatControl.Start environment.platform before.bus before.world before.inputs fetch after) :
      Step environment profiles haltProfile waitProfile (.ordinary before) (.repeatStarted fetch) (.repeating after)
  | repeating (before after : RepeatControl.State World) (event : RepeatControl.Event)
      (execution : RepeatControl.Step environment profiles before event after) :
      Step environment profiles haltProfile waitProfile (.repeating before) (.repeating event) (.repeating after)
  | exported (before : RepeatControl.State World) (after : InputControl.State World)
      (execution : RepeatControl.Export before after) :
      Step environment profiles haltProfile waitProfile (.repeating before) .exported (.ordinary after)

/-- Finite traces compose actual one-step relations. Empty traces assert no
progress or termination. Device availability and infinite-run behavior are
not assumed; full microclock refinement remains an independent obligation. -/
inductive Steps {World : Type} (environment : InterruptLifecycle.Environment World)
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile) :
    GlobalState World → List Event → GlobalState World → Prop where
  | refl (state : GlobalState World) :
      Steps environment profiles haltProfile waitProfile state [] state
  | next {before middle after : GlobalState World} {event : Event} {events : List Event} :
      Step environment profiles haltProfile waitProfile before event middle →
      Steps environment profiles haltProfile waitProfile middle events after →
      Steps environment profiles haltProfile waitProfile before (event :: events) after


/-- Parsing a REP changes the consumed machine, never the outer arbitration
fields or the current input sample. This states the precise prior-bus binding. -/
theorem repeat_start_keeps_prior_arbitration {World : Type}
    {platform : OperandBus.Platform World} {before : BusControl.State}
    {world : World} {inputs : Inputs} {fetch : List PrefetchBus.Event}
    {after : RepeatControl.State World}
    (started : RepeatControl.Start platform before world inputs fetch after) :
    after.bus.cycleActive = before.cycleActive ∧
    after.bus.acknowledge = before.acknowledge ∧
    after.bus.pendingRequest0 = before.pendingRequest0 ∧
    after.bus.pendingRequest1 = before.pendingRequest1 ∧ after.inputs = inputs := by
  cases started
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem steps_trans {World : Type} {environment : InterruptLifecycle.Environment World}
    {profiles : ExecutionData.Profiles} {haltProfile : InputControl.HaltTrapProfile}
    {waitProfile : InputControl.WaitResumeProfile} {before middle after : GlobalState World}
    {first second : List Event}
    (head : Steps environment profiles haltProfile waitProfile before first middle)
    (tail : Steps environment profiles haltProfile waitProfile middle second after) :
    Steps environment profiles haltProfile waitProfile before (first ++ second) after := by
  induction head with
  | refl state => exact tail
  | next step rest ih => exact Steps.next step (ih tail)

theorem export_keeps_actual_arch_and_world {World : Type}
    {environment : InterruptLifecycle.Environment World} {profiles : ExecutionData.Profiles}
    {haltProfile : InputControl.HaltTrapProfile} {waitProfile : InputControl.WaitResumeProfile}
    {before : RepeatControl.State World} {after : InputControl.State World}
    (step : Step environment profiles haltProfile waitProfile (.repeating before) .exported (.ordinary after)) :
    after.world = before.world ∧ after.bus.machine.arch = before.bus.machine.arch := by
  cases step with
  | exported before after execution =>
      exact RepeatControl.export_preserves_actual_arch_and_world execution

theorem no_iteration_export {World : Type} {before : RepeatControl.State World}
    {after : InputControl.State World} (phase : before.phase = .iteration) :
    ¬RepeatControl.Export before after := by
  intro exported
  cases exported <;> simp_all

def resetReturn {World : Type} (before : RepeatControl.State World) (inputs : Inputs) :
    InputControl.State World :=
  InputControl.resetHeld (RepeatControl.asInput (RepeatControl.resetStop before inputs)) inputs

/-- A concrete three-event composition: REP reset, held-state export, then
actual ResetCompletion-based release. The completion premise is the CPU's
existing reset relation, not a supplied successful application outcome. -/
theorem reset_export_release_trace {World : Type}
    (environment : InterruptLifecycle.Environment World) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (before : RepeatControl.State World) (highInputs lowInputs : Inputs) (machine : Machine)
    (high : highInputs.reset = true) (low : lowInputs.reset = false)
    (completion : ResetCompletion (resetReturn before highInputs).bus.machine machine)
    (noInternal : machine.pending.internal = none)
    (noSingleStep : machine.pending.singleStep = false)
    (firstFetch : machine.prefetch.nextOffset = machine.arch.ip) :
    Steps environment profiles haltProfile waitProfile (.repeating before)
      [.repeating .resetStopped, .exported, .ordinary .resetReleased]
      (.ordinary (InputControl.resetReleased (resetReturn before highInputs) lowInputs machine)) := by
  apply Steps.next
  · exact Step.repeating before (RepeatControl.resetStop before highInputs) .resetStopped
      (RepeatControl.Step.reset before highInputs high)
  apply Steps.next
  · apply Step.exported
    apply RepeatControl.Export.resetStopped (RepeatControl.resetStop before highInputs)
    · rfl
    · rfl
    · exact high
  apply Steps.next
  · apply Step.ordinary
    exact InputControl.Step.release (resetReturn before highInputs) lowInputs machine
      low rfl rfl completion noInternal noSingleStep firstFetch
  exact Steps.refl _

end RunControl
end SectorLisp.Intel8086

#print axioms SectorLisp.Intel8086.RunControl.steps_trans
#print axioms SectorLisp.Intel8086.RunControl.export_keeps_actual_arch_and_world
#print axioms SectorLisp.Intel8086.RunControl.no_iteration_export
#print axioms SectorLisp.Intel8086.RunControl.reset_export_release_trace

#print axioms SectorLisp.Intel8086.RunControl.repeat_start_keeps_prior_arbitration
