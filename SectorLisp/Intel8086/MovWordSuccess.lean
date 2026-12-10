import SectorLisp.Intel8086.MovWordReceipt
import SectorLisp.Intel8086.MovWordCorrespondence

namespace SectorLisp.Intel8086
namespace MovWordSuccess

/-- These public event projections are the same exact response trace. -/
theorem response_projections_agree (events : List MovWordAbort.Event) :
    MovWordReceipt.responseBeats events = MovWordCorrespondence.responseBeats events := by
  induction events with
  | nil => rfl
  | cons event events ih =>
      cases event <;> simp_all [MovWordReceipt.responseBeats, MovWordCorrespondence.responseBeats]

/-- Completion plus actual legal Steps produces the receipt previously
required by correspondence. No WriteWord/Action outcome is an input. -/
theorem completed_write_from_actual_trace {World : Type} (platform : OperandBus.Platform World)
    (before : InputControl.State World) (fetch : List PrefetchBus.Event)
    (began final : MovWordAbort.State World) (events : List MovWordAbort.Event)
    (initial : MovWordAbort.Start platform before fetch began)
    (history : MovWordAbort.Steps platform began events final) (completed : final.phase = .completed) :
    MovWordCorrespondence.CompletedWrite platform began final events
      (MovWordCorrespondence.responseBeats events) := by
  refine ⟨completed, rfl, ?_⟩
  have receipt := MovWordReceipt.completed_trace_is_word_write platform before fetch began final
    events initial history completed
  simpa only [response_projections_agree] using receipt

/-- RAM projection is an observed platform invariant, not a supplied whole
CPU/Action answer. Every data response constructor already refreshes RAM from
its actual returned World; preservation across later samples/control steps
still needs a dedicated invariant theorem. -/
theorem completed_trace_transfer {World : Type} (platform : OperandBus.Platform World)
    (before : InputControl.State World) (fetch : List PrefetchBus.Event)
    (began final : MovWordAbort.State World) (events : List MovWordAbort.Event)
    (initial : MovWordAbort.Start platform before fetch began)
    (history : MovWordAbort.Steps platform began events final) (completed : final.phase = .completed)
    (ram : final.frame.bus.machine.arch.memory = platform.ram final.frame.world) :
    TransferBus.Action platform began.selected
      (.mov .word (.mem began.destination) began.source.asSource)
      began.original began.frame.world (MovWordCorrespondence.responseBeats events)
      final.frame.bus.machine.arch final.frame.world := by
  exact MovWordCorrespondence.successful_prefix_transfer platform before fetch began final events
    (MovWordCorrespondence.responseBeats events) initial history
    (completed_write_from_actual_trace platform before fetch began final events initial history completed) ram

theorem completed_trace_data_action {World : Type} (platform : OperandBus.Platform World)
    (profiles : ExecutionData.Profiles) (length : Nat)
    (before : InputControl.State World) (fetch : List PrefetchBus.Event)
    (began final : MovWordAbort.State World) (events : List MovWordAbort.Event)
    (initial : MovWordAbort.Start platform before fetch began)
    (history : MovWordAbort.Steps platform began events final) (completed : final.phase = .completed)
    (ram : final.frame.bus.machine.arch.memory = platform.ram final.frame.world) :
    ExecutionData.Action platform profiles began.selected length
      (.mov .word (.mem began.destination) began.source.asSource) began.original began.frame.world
      (MovWordCorrespondence.responseBeats events)
      (ExecutionData.advance began.original final.frame.bus.machine.arch length) final.frame.world := by
  exact MovWordCorrespondence.successful_prefix_data_action platform profiles length before fetch began final events
    (MovWordCorrespondence.responseBeats events) initial history
    (completed_write_from_actual_trace platform before fetch began final events initial history completed) ram

/-- The same actual Parsed/Start witness supplies instruction and length.
Retirement is admitted only after observed completion, RESET low, idle bus,
no INTA, and actual RAM projection; its output uses existing retirement. -/
theorem decoded_completed_trace_ready {World : Type} (platform : OperandBus.Platform World)
    (profiles : ExecutionData.Profiles) (before : InputControl.State World)
    (consumed : Machine) (readWorld : World)
    (parsed : ExecutionData.Parsed platform before.bus.machine consumed before.world readWorld)
    (destination : EA16) (selected : Option Segment) (source : MovWordAbort.StoreSource)
    (began final : MovWordAbort.State World) (events : List MovWordAbort.Event)
    (initial : MovWordAbort.Start platform before parsed.events began)
    (sameBegin : began = MovWordAbort.start
      (MovWordAbort.decodedBus before.bus consumed parsed.decoded.rawPrefixes) readWorld before.inputs
      destination selected source)
    (instruction : parsed.decoded.instruction = .mov .word (.mem destination) source.asSource)
    (context : ExecutionData.completedContext parsed.decoded.rawPrefixes = .ok selected)
    (history : MovWordAbort.Steps platform began events final) (completed : final.phase = .completed)
    (ram : final.frame.bus.machine.arch.memory = platform.ram final.frame.world)
    (noReset : final.inputs.reset = false) (idle : final.frame.bus.cycleActive = false)
    (noAcknowledge : final.frame.bus.acknowledge = none) :
    ExecutionData.Action platform profiles selected parsed.decoded.length parsed.decoded.instruction
      consumed.arch readWorld (MovWordCorrespondence.responseBeats events)
      (ExecutionData.advance consumed.arch final.frame.bus.machine.arch parsed.decoded.length) final.frame.world ∧
    MovWordCorrespondence.ReadyRetirement platform profiles before parsed.events events
      (MovWordCorrespondence.responseBeats events)
      (MovWordCorrespondence.retireParsed platform profiles before consumed readWorld parsed final) := by
  have receipt := completed_write_from_actual_trace platform before parsed.events began final events
    initial history completed
  constructor
  · have action := completed_trace_data_action platform profiles parsed.decoded.length before parsed.events
      began final events initial history completed ram
    have original : began.original = consumed.arch := by rw [sameBegin]; rfl
    have world : began.frame.world = readWorld := by rw [sameBegin]; rfl
    have segment : began.selected = selected := by rw [sameBegin]; rfl
    have destinationMatch : began.destination = destination := by rw [sameBegin]; rfl
    have sourceMatch : began.source = source := by rw [sameBegin]; rfl
    simpa only [original, world, segment, destinationMatch, sourceMatch, ← instruction] using action
  · exact MovWordCorrespondence.ReadyRetirement.done before consumed readWorld parsed destination selected source
      began final events (MovWordCorrespondence.responseBeats events) initial sameBegin instruction context
      history receipt ram noReset idle noAcknowledge

/- Remaining exact RAM obligations:
1. aligned/low/high response post-state uses ExecutionPhases.refreshed /
   OperandBus.refresh with the actual returned World, so its RAM projection
   is definitionally platform.ram(actualWorld), not oldWorld or a RAM oracle.
2. sampled/control steps preserve both World and architecture; use
   EpochInput.sampleFrame_cpu_and_world and BusControl.step_preserves_execution.
3. completed phase must follow a real response, so arbitrary initial RAM
   coherence is unnecessary for this narrow successful store; general empty
   prefixes still require an actual initial RAM-projection invariant.
No extra weak PlatformConsistent predicate is introduced. Full event/input
mapping into InputControl.InstructionEpoch, other families and unfinished
T1/Tw RESET remain OPEN. These are source-only pending remote host checks. -/

end MovWordSuccess
end SectorLisp.Intel8086

#print axioms SectorLisp.Intel8086.MovWordSuccess.response_projections_agree
#print axioms SectorLisp.Intel8086.MovWordSuccess.completed_write_from_actual_trace
#print axioms SectorLisp.Intel8086.MovWordSuccess.completed_trace_transfer
#print axioms SectorLisp.Intel8086.MovWordSuccess.completed_trace_data_action
#print axioms SectorLisp.Intel8086.MovWordSuccess.decoded_completed_trace_ready
