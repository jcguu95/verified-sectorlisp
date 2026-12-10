import SectorLisp.Intel8086.FetchDecodeStream

namespace SectorLisp.Intel8086
namespace FetchInstructionExecution

/-- Start from the ACTUAL decoded stream endpoint, including pending NMI,
owner, request latches and current input/observation token. This must not be
reconstructed from a pre-fetch original/old consumed machine. -/
def beginData {World : Type} (consumed : RequestObservation.State World)
    (raw : RawPrefixes) : RequestEpochInput.State World :=
  let begun := ExecutionPhases.begin consumed.frame.bus consumed.frame.world raw
  ⟨begun, consumed.inputs, consumed.awaiting⟩

def retired {World : Type} (profiles : ExecutionData.Profiles) (instruction : Instruction)
    (original : RequestObservation.State World) (dataEnd : RequestEpochInput.State World)
    (actualArch : ArchitecturalState) : RequestObservation.State World :=
  let returned := ExecutionPhases.retire profiles instruction original.frame.bus.machine dataEnd.frame actualArch
  ⟨returned, dataEnd.inputs, dataEnd.awaiting⟩

/-- Real replacement instruction epoch: actual typed-fetch/queue decode,
exact prefix context, actual data-event history and actual typed Action share
one consumed endpoint and final World/beat list. The post-state is computed;
no legacy Parsed/read-bytes premise or desired machine is accepted. -/
inductive Execute {World : Type} (platform : OperandBus.Platform World)
    (profiles : ExecutionData.Profiles) : RequestObservation.State World → List FetchDecodeStream.Event →
    List RequestEpochInput.Event → List BusAccess.Beat → RequestObservation.State World → Prop where
  | actual (original consumed : RequestObservation.State World)
      (parsed : FetchDecodeStream.Parsed platform original consumed)
      (selected : Option Segment) (events : List RequestEpochInput.Event) (beats : List BusAccess.Beat)
      (dataEnd : RequestEpochInput.State World) (actualArch : ArchitecturalState)
      (idle : original.frame.bus.cycleActive = false) (noAck : original.frame.bus.acknowledge = none)
      (consumedIdle : consumed.frame.bus.cycleActive = false) (consumedNoAck : consumed.frame.bus.acknowledge = none)
      (context : ExecutionData.completedContext parsed.decoded.rawPrefixes = .ok selected)
      (history : RequestEpochInput.Steps platform (beginData consumed parsed.decoded.rawPrefixes) events beats dataEnd)
      (action : ExecutionData.Action platform profiles selected parsed.decoded.length parsed.decoded.instruction
        consumed.frame.bus.machine.arch consumed.frame.world beats actualArch dataEnd.frame.world)
      (finalLow : dataEnd.inputs.reset = false) (finalRunning : dataEnd.frame.bus.machine.mode = .running)
      (finalIdle : dataEnd.frame.bus.cycleActive = false) (finalNoAck : dataEnd.frame.bus.acknowledge = none) :
      Execute platform profiles original parsed.events events beats
        (retired profiles parsed.decoded.instruction original dataEnd actualArch)

/-- Pure model view change, not a physical CPU/memory transition. It permits
using a reached instruction boundary as the administrative fetch view while
preserving its exact machine, World, current Inputs and consumed token. -/
def forFetch {World : Type} (before : RequestObservation.State World) : RequestObservation.State World :=
  { before with frame := { before.frame with phase := .data } }

/-- Nonempty queue provenance is a real finite HISTORY certificate: start
empty, then chain actual typed refill/EU-consume/input events and actual decoded
execution. No arbitrary initialized code bytes or RAM-snapshot equality is
used. Execute includes the real parser/Action, not a caller-claimed writeback. -/
inductive QueueHistory {World : Type} (platform : OperandBus.Platform World)
    (profiles : ExecutionData.Profiles) : RequestObservation.State World → Prop where
  | empty (state : RequestObservation.State World)
      (empty : state.frame.bus.machine.prefetch.bytes = []) : QueueHistory platform profiles state
  | streamed (before after : RequestObservation.State World) (first : Bool)
      (events : List FetchDecodeStream.Event) (bytes : List Byte)
      (previous : QueueHistory platform profiles before)
      (read : FetchDecodeStream.ReadBytes platform first before events bytes after) :
      QueueHistory platform profiles after
  | executed (before after : RequestObservation.State World)
      (fetch : List FetchDecodeStream.Event) (events : List RequestEpochInput.Event) (beats : List BusAccess.Beat)
      (previous : QueueHistory platform profiles before)
      (execution : Execute platform profiles before fetch events beats after) : QueueHistory platform profiles after
  | view (before : RequestObservation.State World) (previous : QueueHistory platform profiles before) :
      QueueHistory platform profiles (forFetch before)

def returnedInput {World : Type} (before : RequestRunControl.Ordinary World)
    (after : RequestObservation.State World) : RequestRunControl.Ordinary World :=
  ⟨InputControl.afterInstruction before.input after.frame after.inputs, after.awaiting⟩

inductive Event where
  | instruction (fetch : List FetchDecodeStream.Event) (events : List RequestEpochInput.Event)
      (beats : List BusAccess.Beat)

/-- Actual replacement for InputControl's old instruction constructor. The
other dispatcher paths must retain their request-aware guards separately.
Existing old InstructionEpoch cannot be recovered by erasing fetch input/NMI/
owner events, so this is an additive new rule instead of an unsound projection. -/
inductive InputStep {World : Type} (platform : OperandBus.Platform World)
    (profiles : ExecutionData.Profiles) : RequestRunControl.Ordinary World → Event →
    RequestRunControl.Ordinary World → Prop where
  | instruction (before : RequestRunControl.Ordinary World) (after : RequestObservation.State World)
      (fetch : List FetchDecodeStream.Event) (events : List RequestEpochInput.Event) (beats : List BusAccess.Beat)
      (canOperate : InputControl.CanOperate before.input) (boundary : before.input.phase = .boundary)
      (running : before.input.bus.machine.mode = .running)
      (decision : InterruptControl.chooseBoundary before.input.bus.machine.arch.flags
        before.input.bus.machine.pending before.input.bus.machine.recognition before.input.inputs.intr = .executeNext)
      (queue : QueueHistory platform profiles (RequestRunControl.ordinaryView before))
      (execution : Execute platform profiles (RequestRunControl.ordinaryView before) fetch events beats after) :
      InputStep platform profiles before (.instruction fetch events beats) (returnedInput before after)

theorem begin_keeps_actual_decoded_inputs_token {World : Type}
    (consumed : RequestObservation.State World) (raw : RawPrefixes) :
    (beginData consumed raw).inputs = consumed.inputs ∧
    (beginData consumed raw).awaiting = consumed.awaiting ∧
    (beginData consumed raw).frame.world = consumed.frame.world := ⟨rfl, rfl, rfl⟩

theorem begin_keeps_actual_decoded_pending_and_owner {World : Type}
    (consumed : RequestObservation.State World) (raw : RawPrefixes) :
    (beginData consumed raw).frame.bus.machine.pending = consumed.frame.bus.machine.pending ∧
    (beginData consumed raw).frame.bus.machine.busOwner = consumed.frame.bus.machine.busOwner ∧
    (beginData consumed raw).frame.bus.pendingRequest0 = consumed.frame.bus.pendingRequest0 ∧
    (beginData consumed raw).frame.bus.pendingRequest1 = consumed.frame.bus.pendingRequest1 := ⟨rfl, rfl, rfl, rfl⟩

theorem retirement_keeps_actual_final_world_inputs_token {World : Type}
    (profiles : ExecutionData.Profiles) (instruction : Instruction)
    (original : RequestObservation.State World) (dataEnd : RequestEpochInput.State World)
    (arch : ArchitecturalState) :
    (retired profiles instruction original dataEnd arch).frame.world = dataEnd.frame.world ∧
    (retired profiles instruction original dataEnd arch).inputs = dataEnd.inputs ∧
    (retired profiles instruction original dataEnd arch).awaiting = dataEnd.awaiting := ⟨rfl, rfl, rfl⟩

theorem retirement_keeps_actual_final_nmi {World : Type}
    (profiles : ExecutionData.Profiles) (instruction : Instruction)
    (original : RequestObservation.State World) (dataEnd : RequestEpochInput.State World)
    (arch : ArchitecturalState) :
    (retired profiles instruction original dataEnd arch).frame.bus.machine.pending.nmi =
      dataEnd.frame.bus.machine.pending.nmi := by
  simpa only [retired, ExecutionPhases.retire] using
    Retirement.finish_preserves_nmi_latch instruction original.frame.bus.machine
      { dataEnd.frame.bus.machine with arch := arch } .completed profiles.trapSampling

theorem retirement_keeps_actual_request_latches {World : Type}
    (profiles : ExecutionData.Profiles) (instruction : Instruction)
    (original : RequestObservation.State World) (dataEnd : RequestEpochInput.State World)
    (arch : ArchitecturalState) :
    (retired profiles instruction original dataEnd arch).frame.bus.pendingRequest0 = dataEnd.frame.bus.pendingRequest0 ∧
    (retired profiles instruction original dataEnd arch).frame.bus.pendingRequest1 = dataEnd.frame.bus.pendingRequest1 :=
  ⟨rfl, rfl⟩

theorem input_rule_keeps_actual_machine_world_inputs_token {World : Type}
    (before : RequestRunControl.Ordinary World) (after : RequestObservation.State World) :
    (returnedInput before after).input.bus = after.frame.bus ∧
    (returnedInput before after).input.world = after.frame.world ∧
    (returnedInput before after).input.inputs = after.inputs ∧
    (returnedInput before after).awaiting = after.awaiting := ⟨rfl, rfl, rfl, rfl⟩

theorem executed_endpoint_has_real_queue_history {World : Type}
    {platform : OperandBus.Platform World} {profiles : ExecutionData.Profiles}
    {before after : RequestObservation.State World} {fetch : List FetchDecodeStream.Event}
    {events : List RequestEpochInput.Event} {beats : List BusAccess.Beat}
    (previous : QueueHistory platform profiles before)
    (execution : Execute platform profiles before fetch events beats after) :
    QueueHistory platform profiles after := QueueHistory.executed before after fetch events beats previous execution

/- OPEN: actual status/frame remote host diagnostics, replacing all ordinary/REP/fault
legacy parse starts and carrying QueueHistory through reset/interrupt/IRET;
manual instruction decoding soundness/completeness; source-phase recognition
while fetching; full microclock/QS/INTA/entry waveforms. QueueHistory certifies
queue provenance from actual reads/execution, not arbitrary reachability of
all machine fields. Program initial control/world preconditions remain needed.
No result machine, arbitrary caller read-bytes, or erased NMI input history is
used to manufacture a successful instruction epoch. -/

end FetchInstructionExecution
end SectorLisp.Intel8086

#print axioms SectorLisp.Intel8086.FetchInstructionExecution.begin_keeps_actual_decoded_inputs_token
#print axioms SectorLisp.Intel8086.FetchInstructionExecution.begin_keeps_actual_decoded_pending_and_owner
#print axioms SectorLisp.Intel8086.FetchInstructionExecution.retirement_keeps_actual_final_world_inputs_token
#print axioms SectorLisp.Intel8086.FetchInstructionExecution.retirement_keeps_actual_final_nmi
#print axioms SectorLisp.Intel8086.FetchInstructionExecution.retirement_keeps_actual_request_latches
#print axioms SectorLisp.Intel8086.FetchInstructionExecution.input_rule_keeps_actual_machine_world_inputs_token
#print axioms SectorLisp.Intel8086.FetchInstructionExecution.executed_endpoint_has_real_queue_history
