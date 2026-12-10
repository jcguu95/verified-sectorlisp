import SectorLisp.Intel8086.FetchInitialCursorAnchor
import SectorLisp.Intel8086.HaltFetchExecuteBridge
import SectorLisp.Intel8086.WaitInterruptRecognition

namespace SectorLisp.Intel8086
namespace AnchoredFetchDispatch

inductive Event where
  | instruction (fetch : List FetchDecodeStream.Event) (events : List RequestEpochInput.Event)
      (beats : List BusAccess.Beat)
  | waitStarted (fetch : List FetchDecodeStream.Event)
  | administrative (event : RequestObservation.Event)
  | idleControl (event : InputControl.Event)
  | waitRecognition (event : WaitInterruptRecognition.Event)

/-- Actual executable transition relation replacing the old queue-history
premise, not an arbitrary after-state wrapper. Every instruction uses the real
fetch/decode/data/retirement relation, WAIT uses the real decoded endpoint,
and idle/request/recognition edges use actual controller transitions. Each
new instruction entry explicitly requires current boundary cursor alignment;
proving its preservation from every typed family remains a separate debt. -/
inductive KernelStep {World : Type} (environment : InterruptLifecycle.Environment World)
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile) : RequestRunControl.Ordinary World →
    Event → RequestRunControl.Ordinary World → Prop where
  | instruction (before : RequestRunControl.Ordinary World) (after : RequestObservation.State World)
      (fetch : List FetchDecodeStream.Event) (events : List RequestEpochInput.Event) (beats : List BusAccess.Beat)
      (canOperate : InputControl.CanOperate before.input) (boundary : before.input.phase = .boundary)
      (running : before.input.bus.machine.mode = .running)
      (aligned : FetchInitialCursorAnchor.AtBoundary before.input.bus.machine)
      (decision : InterruptControl.chooseBoundary before.input.bus.machine.arch.flags
        before.input.bus.machine.pending before.input.bus.machine.recognition before.input.inputs.intr = .executeNext)
      (actual : FetchInstructionExecution.Execute environment.platform profiles
        (RequestRunControl.ordinaryView before) fetch events beats after) :
      KernelStep environment profiles haltProfile waitProfile before (.instruction fetch events beats)
        (FetchInstructionExecution.returnedInput before after)
  | waitStarted (before : RequestRunControl.Ordinary World) (consumed : RequestObservation.State World)
      (parsed : FetchDecodeStream.Parsed environment.platform (RequestRunControl.ordinaryView before) consumed)
      (canOperate : InputControl.CanOperate before.input) (boundary : before.input.phase = .boundary)
      (running : before.input.bus.machine.mode = .running)
      (aligned : FetchInitialCursorAnchor.AtBoundary before.input.bus.machine)
      (decision : InterruptControl.chooseBoundary before.input.bus.machine.arch.flags
        before.input.bus.machine.pending before.input.bus.machine.recognition before.input.inputs.intr = .executeNext)
      (isWait : parsed.decoded.instruction = .wait) (selected : Option Segment)
      (context : ExecutionData.completedContext parsed.decoded.rawPrefixes = .ok selected)
      (low : consumed.inputs.reset = false) (consumedRunning : consumed.frame.bus.machine.mode = .running)
      (idle : consumed.frame.bus.cycleActive = false) (noAck : consumed.frame.bus.acknowledge = none) :
      KernelStep environment profiles haltProfile waitProfile before (.waitStarted parsed.events)
        (WaitHaltFetchControl.waitStarted before consumed parsed.decoded)
  | administrative (before : RequestRunControl.Ordinary World) (after : RequestObservation.State World)
      (event : RequestObservation.Event) (allowed : RequestRunControl.Administrative event)
      (canOperate : InputControl.CanOperate before.input)
      (actual : RequestObservation.Step (RequestRunControl.ordinaryView before) event after) :
      KernelStep environment profiles haltProfile waitProfile before (.administrative event)
        (RequestRunControl.afterOrdinaryObservation before after)
  | idleControl (before : RequestRunControl.Ordinary World) (after : InputControl.State World)
      (event : InputControl.Event) (allowed : WaitHaltFetchControl.PureControl event)
      (actual : InputControl.Step environment profiles haltProfile waitProfile before.input event after) :
      KernelStep environment profiles haltProfile waitProfile before (.idleControl event) ⟨after, before.awaiting⟩
  | waitRecognition (before after : RequestRunControl.Ordinary World) (event : WaitInterruptRecognition.Event)
      (actual : WaitInterruptRecognition.Step environment waitProfile before event after) :
      KernelStep environment profiles haltProfile waitProfile before (.waitRecognition event) after

/-- Actual finite history starts ONLY from empty+nextOffset=IP, never from the
old empty-byte predicate or an arbitrary nonempty queue. The one actual initial observation is unconsumed, so old true request pulses
cannot bypass mandatory latch through a caller-selected false token. No free
queue-equality constructor or desired machine/bytes/success oracle is accepted. Only the
actual KernelStep above extends this anchored ordinary/WAIT/HLT history. -/
inductive History {World : Type} (environment : InterruptLifecycle.Environment World)
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile) : RequestRunControl.Ordinary World → Prop where
  | initial (state : RequestRunControl.Ordinary World)
      (anchor : FetchInitialCursorAnchor.Initial (RequestRunControl.ordinaryView state))
      (canOperate : InputControl.CanOperate state.input) (boundary : state.input.phase = .boundary)
      (running : state.input.bus.machine.mode = .running) (freshObservation : state.awaiting = true) :
      History environment profiles haltProfile waitProfile state
  | next {before after : RequestRunControl.Ordinary World} {event : Event}
      (actual : KernelStep environment profiles haltProfile waitProfile before event after)
      (previous : History environment profiles haltProfile waitProfile before) :
      History environment profiles haltProfile waitProfile after

/-- Drop-in history guard for the new executable dispatcher: the past is an
anchored finite actual history, not the legacy permissive QueueHistory seed. -/
inductive Step {World : Type} (environment : InterruptLifecycle.Environment World)
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile) : RequestRunControl.Ordinary World →
    Event → RequestRunControl.Ordinary World → Prop where
  | actual {before after : RequestRunControl.Ordinary World} {event : Event}
      (previous : History environment profiles haltProfile waitProfile before)
      (transition : KernelStep environment profiles haltProfile waitProfile before event after) :
      Step environment profiles haltProfile waitProfile before event after

theorem every_history_has_anchored_origin {World : Type}
    {environment : InterruptLifecycle.Environment World} {profiles : ExecutionData.Profiles}
    {haltProfile : InputControl.HaltTrapProfile} {waitProfile : InputControl.WaitResumeProfile}
    {state : RequestRunControl.Ordinary World}
    (history : History environment profiles haltProfile waitProfile state) :
    ∃ origin : RequestRunControl.Ordinary World,
      FetchInitialCursorAnchor.Initial (RequestRunControl.ordinaryView origin) ∧
      InputControl.CanOperate origin.input ∧ origin.input.phase = .boundary ∧
      origin.input.bus.machine.mode = .running ∧ origin.awaiting = true := by
  induction history with
  | initial => exact ⟨_, by assumption, by assumption, by assumption, by assumption, by assumption⟩
  | next actual previous ih => exact ih

theorem dispatch_preserves_reached_history {World : Type}
    {environment : InterruptLifecycle.Environment World} {profiles : ExecutionData.Profiles}
    {haltProfile : InputControl.HaltTrapProfile} {waitProfile : InputControl.WaitResumeProfile}
    {before after : RequestRunControl.Ordinary World} {event : Event}
    (step : Step environment profiles haltProfile waitProfile before event after) :
    History environment profiles haltProfile waitProfile after := by
  cases step
  apply History.next <;> assumption

theorem instruction_entry_requires_actual_cursor_alignment {World : Type}
    {environment : InterruptLifecycle.Environment World} {profiles : ExecutionData.Profiles}
    {haltProfile : InputControl.HaltTrapProfile} {waitProfile : InputControl.WaitResumeProfile}
    {before after : RequestRunControl.Ordinary World} {fetch : List FetchDecodeStream.Event}
    {events : List RequestEpochInput.Event} {beats : List BusAccess.Beat}
    (actual : KernelStep environment profiles haltProfile waitProfile before (.instruction fetch events beats) after) :
    FetchInitialCursorAnchor.AtBoundary before.input.bus.machine := by cases actual; assumption

theorem wait_entry_requires_actual_cursor_alignment {World : Type}
    {environment : InterruptLifecycle.Environment World} {profiles : ExecutionData.Profiles}
    {haltProfile : InputControl.HaltTrapProfile} {waitProfile : InputControl.WaitResumeProfile}
    {before after : RequestRunControl.Ordinary World} {fetch : List FetchDecodeStream.Event}
    (actual : KernelStep environment profiles haltProfile waitProfile before (.waitStarted fetch) after) :
    FetchInitialCursorAnchor.AtBoundary before.input.bus.machine := by cases actual; assumption

/- OPEN: universal sequential next-IP correspondence from every actual typed
Action and alignment-preservation across every retirement; RESET/interrupt/
IRET/REP history integration and executable main-export substitution; physical
microclock/QS. An alignment proof is an explicit CURRENT-state entry obligation,
not a claimed future CPU answer. This is an executable restricted ordinary/
WAIT/HLT dispatch-history candidate, not a completed full CPU transition model.
No old canonical source, byte provenance or formal evidence is replaced. -/
end AnchoredFetchDispatch
end SectorLisp.Intel8086

#print axioms SectorLisp.Intel8086.AnchoredFetchDispatch.every_history_has_anchored_origin
#print axioms SectorLisp.Intel8086.AnchoredFetchDispatch.dispatch_preserves_reached_history
#print axioms SectorLisp.Intel8086.AnchoredFetchDispatch.instruction_entry_requires_actual_cursor_alignment
#print axioms SectorLisp.Intel8086.AnchoredFetchDispatch.wait_entry_requires_actual_cursor_alignment
