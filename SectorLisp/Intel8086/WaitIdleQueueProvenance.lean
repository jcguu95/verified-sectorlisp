import SectorLisp.Intel8086.HaltFetchExecuteBridge
import SectorLisp.Intel8086.WaitInterruptRecognition

namespace SectorLisp.Intel8086
namespace WaitIdleQueueProvenance

/-- Actual arbitration preserves the whole prefetch state, not just bytes.
No fake bus response or arbitrary state equality is used as a control event. -/
theorem actual_bus_control_keeps_queue {before after : BusControl.State} {hold : Bool}
    {event : BusControl.Event} {cause : Option InterruptControl.Cause}
    (actual : BusControl.Step before hold event after cause) :
    after.machine.prefetch = before.machine.prefetch := by
  cases actual <;> rfl

theorem actual_observation_keeps_queue {World : Type}
    {before after : RequestObservation.State World} {event : RequestObservation.Event}
    (actual : RequestObservation.Step before event after) :
    after.frame.bus.machine.prefetch = before.frame.bus.machine.prefetch := by
  cases actual with
  | observed => rfl
  | maximum => rfl
  | minimum => rfl
  | control =>
      apply actual_bus_control_keeps_queue
      assumption

theorem actual_idle_control_keeps_queue {World : Type}
    {environment : InterruptLifecycle.Environment World} {profiles : ExecutionData.Profiles}
    {haltProfile : InputControl.HaltTrapProfile} {waitProfile : InputControl.WaitResumeProfile}
    {before after : InputControl.State World} {event : InputControl.Event}
    (allowed : WaitHaltFetchControl.PureControl event)
    (actual : InputControl.Step environment profiles haltProfile waitProfile before event after) :
    after.bus.machine.prefetch = before.bus.machine.prefetch := by
  cases actual <;> simp_all [WaitHaltFetchControl.PureControl, InputControl.fromWait,
    InputControl.asWait, ResetWait.waitTick, ResetWait.waitReady, ResetWait.waitAgain,
    Retirement.finishData, Retirement.needsQueueReset, InputControl.wakeMachine]
  all_goals split <;> simp

theorem actual_wait_start_keeps_decoded_queue {World : Type}
    (before : RequestRunControl.Ordinary World) (consumed : RequestObservation.State World) (decoded : Decoded) :
    (WaitHaltFetchControl.waitStarted before consumed decoded).input.bus.machine.prefetch =
      consumed.frame.bus.machine.prefetch := by
  simp only [WaitHaltFetchControl.waitStarted, InputControl.fromWait, ResetWait.beginWait,
    ResetWait.waitReady, ExecutionData.beginInstruction]
  split <;> simp

theorem actual_wait_recognition_keeps_queue {World : Type}
    (before : RequestRunControl.Ordinary World) (profile : InputControl.WaitResumeProfile)
    (nextIP : Word) (testReady : Bool) (cause : InterruptControl.Cause) :
    (WaitInterruptRecognition.recognized before profile nextIP testReady cause).input.bus.machine.prefetch =
      before.input.bus.machine.prefetch := rfl

theorem actual_wait_ack_start_keeps_queue {World : Type}
    (before : RequestRunControl.Ordinary World) (profile : InputControl.WaitResumeProfile)
    (nextIP : Word) (testReady : Bool) :
    (WaitInterruptRecognition.acknowledgeStarted before profile nextIP testReady).input.bus.machine.prefetch =
      before.input.bus.machine.prefetch := rfl

/-- Causal extension of the old certificate for the actual missing idle and
recognition paths. There is deliberately NO constructor accepting arbitrary
post-state/queue equality or arbitrary initial nonempty bytes. The stream and
execution edges retain their real parser/history/platform evidence, and the
idle edges retain actual controller relations with the proven queue frame.
This certifies queue provenance, not full reachability of all CPU fields. -/
inductive History {World : Type} (environment : InterruptLifecycle.Environment World)
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile) : RequestRunControl.Ordinary World → Prop where
  | checked (state : RequestRunControl.Ordinary World)
      (actual : FetchInstructionExecution.QueueHistory environment.platform profiles
        (RequestRunControl.ordinaryView state)) : History environment profiles haltProfile waitProfile state
  | fetched (before : RequestRunControl.Ordinary World) (consumed : RequestObservation.State World)
      (parsed : FetchDecodeStream.Parsed environment.platform (RequestRunControl.ordinaryView before) consumed)
      (previous : History environment profiles haltProfile waitProfile before) :
      History environment profiles haltProfile waitProfile (FetchInstructionExecution.returnedInput before consumed)
  | executed (before : RequestRunControl.Ordinary World) (after : RequestObservation.State World)
      (fetch : List FetchDecodeStream.Event) (events : List RequestEpochInput.Event) (beats : List BusAccess.Beat)
      (previous : History environment profiles haltProfile waitProfile before)
      (actual : FetchInstructionExecution.Execute environment.platform profiles
        (RequestRunControl.ordinaryView before) fetch events beats after) :
      History environment profiles haltProfile waitProfile (FetchInstructionExecution.returnedInput before after)
  | waitStarted (before : RequestRunControl.Ordinary World) (consumed : RequestObservation.State World)
      (parsed : FetchDecodeStream.Parsed environment.platform (RequestRunControl.ordinaryView before) consumed)
      (previous : History environment profiles haltProfile waitProfile before)
      (canOperate : InputControl.CanOperate before.input) (boundary : before.input.phase = .boundary)
      (running : before.input.bus.machine.mode = .running)
      (decision : InterruptControl.chooseBoundary before.input.bus.machine.arch.flags
        before.input.bus.machine.pending before.input.bus.machine.recognition before.input.inputs.intr = .executeNext)
      (isWait : parsed.decoded.instruction = .wait) (selected : Option Segment)
      (context : ExecutionData.completedContext parsed.decoded.rawPrefixes = .ok selected)
      (low : consumed.inputs.reset = false) (consumedRunning : consumed.frame.bus.machine.mode = .running)
      (idle : consumed.frame.bus.cycleActive = false) (noAck : consumed.frame.bus.acknowledge = none) :
      History environment profiles haltProfile waitProfile (WaitHaltFetchControl.waitStarted before consumed parsed.decoded)
  | idleControl (before : RequestRunControl.Ordinary World) (after : InputControl.State World)
      (event : InputControl.Event) (previous : History environment profiles haltProfile waitProfile before)
      (allowed : WaitHaltFetchControl.PureControl event)
      (actual : InputControl.Step environment profiles haltProfile waitProfile before.input event after) :
      History environment profiles haltProfile waitProfile ⟨after, before.awaiting⟩
  | administrative (before : RequestRunControl.Ordinary World) (after : RequestObservation.State World)
      (event : RequestObservation.Event) (previous : History environment profiles haltProfile waitProfile before)
      (canOperate : InputControl.CanOperate before.input) (allowed : RequestRunControl.Administrative event)
      (actual : RequestObservation.Step (RequestRunControl.ordinaryView before) event after) :
      History environment profiles haltProfile waitProfile (RequestRunControl.afterOrdinaryObservation before after)
  | recognized (before after : RequestRunControl.Ordinary World) (event : WaitInterruptRecognition.Event)
      (previous : History environment profiles haltProfile waitProfile before)
      (actual : WaitInterruptRecognition.Step environment waitProfile before event after) :
      History environment profiles haltProfile waitProfile after

theorem actual_halt_extends_causal_history {World : Type}
    {environment : InterruptLifecycle.Environment World} {profiles : ExecutionData.Profiles}
    {haltProfile : InputControl.HaltTrapProfile} {waitProfile : InputControl.WaitResumeProfile}
    {before : RequestRunControl.Ordinary World} {after : RequestObservation.State World}
    {fetch : List FetchDecodeStream.Event} {events : List RequestEpochInput.Event}
    (previous : History environment profiles haltProfile waitProfile before)
    (actual : WaitHaltFetchControl.HaltExecute environment.platform profiles
      (RequestRunControl.ordinaryView before) fetch events after) :
    History environment profiles haltProfile waitProfile (FetchInstructionExecution.returnedInput before after) :=
  History.executed before after fetch events [] previous (HaltFetchExecuteBridge.actual_halt_is_execute actual)

/- OPEN: the legacy QueueHistory has no actual idle/recognition constructor,
so this new History must be wired as the queue guard of a new dispatcher;
queue equality ALONE cannot yield the old certificate. No completed global
fetch/WAIT/HLT/RESET/interrupt/IRET dispatcher or physical microclock is claimed.
Actual stack/vector entry and reset invalidation/refetch need separate edges.
HLT is connected to real Execute; WAIT is connected to actual parsed entry,
real EU-only tests/wake and real recognition with whole-queue preservation. -/
end WaitIdleQueueProvenance
end SectorLisp.Intel8086

#print axioms SectorLisp.Intel8086.WaitIdleQueueProvenance.actual_bus_control_keeps_queue
#print axioms SectorLisp.Intel8086.WaitIdleQueueProvenance.actual_observation_keeps_queue
#print axioms SectorLisp.Intel8086.WaitIdleQueueProvenance.actual_idle_control_keeps_queue
#print axioms SectorLisp.Intel8086.WaitIdleQueueProvenance.actual_wait_start_keeps_decoded_queue
#print axioms SectorLisp.Intel8086.WaitIdleQueueProvenance.actual_wait_recognition_keeps_queue
#print axioms SectorLisp.Intel8086.WaitIdleQueueProvenance.actual_wait_ack_start_keeps_queue
#print axioms SectorLisp.Intel8086.WaitIdleQueueProvenance.actual_halt_extends_causal_history
