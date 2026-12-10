import SectorLisp.Intel8086.FetchCursorPhaseProofs
import SectorLisp.Intel8086.WaitHaltActionFacts

namespace SectorLisp.Intel8086
namespace HaltCursorCorrespondence
open FetchInitialCursorAnchor

private theorem actual_bus_arch {before after : BusControl.State} {hold : Bool}
    {event : BusControl.Event} {cause : Option InterruptControl.Cause}
    (actual : BusControl.Step before hold event after cause) : after.machine.arch = before.machine.arch := by
  cases actual <;> rfl

private theorem actual_observation_arch {World : Type}
    {before after : RequestObservation.State World} {event : RequestObservation.Event}
    (actual : RequestObservation.Step before event after) :
    after.frame.bus.machine.arch = before.frame.bus.machine.arch := by
  cases actual with
  | observed => rfl
  | maximum => rfl
  | minimum => rfl
  | control =>
      have preserved := actual_bus_arch (by assumption)
      exact preserved

/-- Real typed-fetch/read/admin events preserve the instruction-start IP and
CS. This is required before using Action.halt's actual next-IP equation; the
consumed endpoint must not be silently identified with a pre-fetch machine. -/
theorem actual_read_keeps_IP_CS {World : Type} {platform : OperandBus.Platform World}
    {first : Bool} {before after : RequestObservation.State World}
    {events : List FetchDecodeStream.Event} {bytes : List Byte}
    (read : FetchDecodeStream.ReadBytes platform first before events bytes after) :
    after.frame.bus.machine.arch.ip = before.frame.bus.machine.arch.ip ∧
    after.frame.bus.machine.arch.segments .cs = before.frame.bus.machine.arch.segments .cs := by
  refine FetchDecodeStream.ReadBytes.rec
    (motive := fun _ before _ _ after _ =>
      after.frame.bus.machine.arch.ip = before.frame.bus.machine.arch.ip ∧
      after.frame.bus.machine.arch.segments .cs = before.frame.bus.machine.arch.segments .cs) ?_ ?_ ?_ ?_ read
  · intro first state
    exact ⟨rfl, rfl⟩
  · intro first before middle after event events bytes running allowed actual rest ih
    have frame := actual_observation_arch actual
    exact ⟨ih.1.trans (congrArg (fun arch => arch.ip) frame),
      ih.2.trans (congrArg (fun arch => arch.segments .cs) frame)⟩
  · intro first before middle after beats status events bytes actual rest ih
    have frame := PrefetchBus.fetch_control_frame (ActualCycleStatus.fetch_has_actual_prefetch_response actual)
    exact ⟨ih.1.trans frame.2.2.1, ih.2.trans (congrFun frame.2.1 .cs)⟩
  · intro first before after value tail bytes events running low queueHead rest ih
    exact ih

/-- Narrow non-oracular HLT retirement alignment. Actual Action.halt supplies
nextIP, actual read preserves the original IP, and actual data history supplies
queue preservation. No claimed post-cursor or desired-machine premise is used.
Other instruction-family sequential correspondence remains OPEN. -/
theorem actual_halt_retirement_aligned {World : Type} {platform : OperandBus.Platform World}
    {profiles : ExecutionData.Profiles} {before after : RequestObservation.State World}
    {fetch : List FetchDecodeStream.Event} {events : List RequestEpochInput.Event}
    (actual : WaitHaltFetchControl.HaltExecute platform profiles before fetch events after)
    (aligned : AtBoundary before.frame.bus.machine) : AtBoundary after.frame.bus.machine := by
  refine @WaitHaltFetchControl.HaltExecute.rec World platform profiles before
    (fun (fetch : List FetchDecodeStream.Event) (events : List RequestEpochInput.Event)
      (after : RequestObservation.State World)
      (_ : WaitHaltFetchControl.HaltExecute platform profiles before fetch events after) =>
      AtBoundary before.frame.bus.machine → AtBoundary after.frame.bus.machine)
    ?_ fetch events after actual aligned
  intro consumed parsed isHalt selected dataEvents dataEnd arch idle noAck
    consumedIdle consumedNoAck context history action low running finalIdle finalNoAck aligned
  have readFrame := actual_read_keeps_IP_CS parsed.read
  have actionFrame := WaitHaltActionFacts.actual_halt_action action
  have nextIP : arch.ip = before.frame.bus.machine.arch.ip + BitVec.ofNat 16 parsed.decoded.length := by
    simpa only [ControlFlow.nextIP, readFrame.1] using actionFrame.2.2.2
  have cursor := FetchCursorPhaseProofs.sequential_data_cursor parsed aligned parsed.decoded.rawPrefixes
    history arch nextIP
  simpa [AtBoundary, FromHead, FetchInstructionExecution.retired, ExecutionPhases.retire,
    Retirement.finishData, Retirement.needsQueueReset] using cursor

end HaltCursorCorrespondence
end SectorLisp.Intel8086

#print axioms SectorLisp.Intel8086.HaltCursorCorrespondence.actual_read_keeps_IP_CS
#print axioms SectorLisp.Intel8086.HaltCursorCorrespondence.actual_halt_retirement_aligned
