import SectorLisp.Intel8086.WaitHaltFetchControl

namespace SectorLisp.Intel8086
namespace HaltFetchExecuteBridge

/-- Reuse the actual generic instruction execution without an additional
result/action oracle: HLT's decoded tag rewrites the existing typed Action and
the computed retirement endpoint. No future device response is introduced. -/
theorem actual_halt_is_execute {World : Type} {platform : OperandBus.Platform World}
    {profiles : ExecutionData.Profiles} {before after : RequestObservation.State World}
    {fetch : List FetchDecodeStream.Event} {events : List RequestEpochInput.Event}
    (actual : WaitHaltFetchControl.HaltExecute platform profiles before fetch events after) :
    FetchInstructionExecution.Execute platform profiles before fetch events [] after := by
  refine @WaitHaltFetchControl.HaltExecute.rec World platform profiles before
    (fun (fetch : List FetchDecodeStream.Event) (events : List RequestEpochInput.Event)
      (after : RequestObservation.State World)
      (_ : WaitHaltFetchControl.HaltExecute platform profiles before fetch events after) =>
      FetchInstructionExecution.Execute platform profiles before fetch events [] after)
    ?_ fetch events after actual
  intro consumed parsed isHalt selected dataEvents dataEnd arch idle noAck
    consumedIdle consumedNoAck context history action low running finalIdle finalNoAck
  have typedAction : ExecutionData.Action platform profiles selected parsed.decoded.length
      parsed.decoded.instruction consumed.frame.bus.machine.arch consumed.frame.world [] arch dataEnd.frame.world := by
    rw [isHalt]
    exact action
  have execution := @FetchInstructionExecution.Execute.actual World platform profiles before consumed parsed selected dataEvents []
    dataEnd arch idle noAck consumedIdle consumedNoAck context history typedAction low running finalIdle finalNoAck
  simpa only [isHalt] using execution

theorem actual_halt_extends_queue_history {World : Type} {platform : OperandBus.Platform World}
    {profiles : ExecutionData.Profiles} {before after : RequestObservation.State World}
    {fetch : List FetchDecodeStream.Event} {events : List RequestEpochInput.Event}
    (previous : FetchInstructionExecution.QueueHistory platform profiles before)
    (actual : WaitHaltFetchControl.HaltExecute platform profiles before fetch events after) :
    FetchInstructionExecution.QueueHistory platform profiles after :=
  FetchInstructionExecution.QueueHistory.executed before after fetch events [] previous
    (actual_halt_is_execute actual)

/-- The returned Input view preserves the whole actual decoded execution
queue, including next-offset metadata, not just selected bytes. -/
theorem returned_halt_keeps_queue {World : Type} (before : RequestRunControl.Ordinary World)
    (after : RequestObservation.State World) :
    (FetchInstructionExecution.returnedInput before after).input.bus.machine.prefetch =
      after.frame.bus.machine.prefetch := rfl

end HaltFetchExecuteBridge
end SectorLisp.Intel8086

#print axioms SectorLisp.Intel8086.HaltFetchExecuteBridge.actual_halt_is_execute
#print axioms SectorLisp.Intel8086.HaltFetchExecuteBridge.actual_halt_extends_queue_history
#print axioms SectorLisp.Intel8086.HaltFetchExecuteBridge.returned_halt_keeps_queue
