import SectorLisp.Intel8086.RequestEpochInput
import SectorLisp.Intel8086.StatusSignals

namespace SectorLisp.Intel8086
namespace ActualCycleStatus

/-- S2,S1,S0 only exist as these maximum-mode status outputs. Kind arguments
are private classification helpers; public relations below fix kind from
actual typed fetch/data/ack evidence and never accept a caller's BusKind. -/
def output (machine : Machine) (kind : StatusSignals.BusKind) : Option StatusSignals.BusBits :=
  match machine.configuration with
  | .minimum => none
  | .maximum => some (StatusSignals.busBits kind)

def startBus {World : Type} (before : RequestObservation.State World) : BusControl.State :=
  { before.frame.bus with cycleActive := true }

def started {World : Type} (before : RequestObservation.State World) : RequestObservation.State World :=
  RequestObservation.controlled before (startBus before)

def finishedWord {World : Type} (platform : OperandBus.Platform World)
    (before : RequestObservation.State World) (world : World) (value : Word) : RequestObservation.State World :=
  let fetchedMachine := PrefetchBus.appendWord platform before.frame.bus.machine world value
  let completedBus : BusControl.State :=
    { before.frame.bus with cycleActive := false, machine := fetchedMachine }
  let completedFrame : ExecutionPhases.State World :=
    { before.frame with world := world, bus := completedBus }
  { frame := completedFrame, inputs := before.inputs, awaiting := before.awaiting }

def finishedOdd {World : Type} (platform : OperandBus.Platform World)
    (before : RequestObservation.State World) (world : World) (value : Byte) : RequestObservation.State World :=
  let fetchedMachine := PrefetchBus.appendOddByte platform before.frame.bus.machine world value
  let completedBus : BusControl.State :=
    { before.frame.bus with cycleActive := false, machine := fetchedMachine }
  let completedFrame : ExecutionPhases.State World :=
    { before.frame with world := world, bus := completedBus }
  { frame := completedFrame, inputs := before.inputs, awaiting := before.awaiting }

/-- Actual completed code read: current CS:prefetchOffset, real capacity/
alignment/device response, and a REAL request-aware cycle-start transition.
The determined status is instruction-fetch even though the memory Beat
encoding is shared with data reads. No arbitrary post-queue or status kind.
This is a cycle-kind certificate, not a full status-pin T1..T4 waveform. -/
inductive FetchCycle {World : Type} (platform : OperandBus.Platform World) :
    RequestObservation.State World → List BusAccess.Beat → Option StatusSignals.BusBits →
    RequestObservation.State World → Prop where
  | word (before : RequestObservation.State World) (world : World) (value : Word)
      (running : before.frame.bus.machine.mode = .running) (noAck : before.frame.bus.acknowledge = none)
      (start : RequestObservation.Step before (.control .busCycleStarted) (started before))
      (owner : before.frame.bus.machine.busOwner = .cpu)
      (aligned : (PrefetchBus.target before.frame.bus.machine).aligned = true)
      (capacity : before.frame.bus.machine.prefetch.bytes.length ≤ 4)
      (response : platform.bus.step before.frame.world
        (.readAlignedWord (PrefetchBus.target before.frame.bus.machine) value) world) :
      FetchCycle platform before [.readAlignedWord (PrefetchBus.target before.frame.bus.machine) value]
        (output before.frame.bus.machine .instructionFetch) (finishedWord platform before world value)
  | initialOdd (before : RequestObservation.State World) (world : World) (value : Byte)
      (running : before.frame.bus.machine.mode = .running) (noAck : before.frame.bus.acknowledge = none)
      (start : RequestObservation.Step before (.control .busCycleStarted) (started before))
      (owner : before.frame.bus.machine.busOwner = .cpu)
      (odd : (PrefetchBus.target before.frame.bus.machine).aligned = false)
      (empty : before.frame.bus.machine.prefetch.bytes = [])
      (response : platform.bus.step before.frame.world
        (.readByte (PrefetchBus.target before.frame.bus.machine) value) world) :
      FetchCycle platform before [.readByte (PrefetchBus.target before.frame.bus.machine) value]
        (output before.frame.bus.machine .instructionFetch) (finishedOdd platform before world value)

/-- Only DATA-epoch responses use this classifier. A memory read Beat alone
cannot distinguish fetch from data; the actual controller path does. -/
def dataKind : BusAccess.Beat → StatusSignals.BusKind
  | .readByte (.memory _) _ | .readAlignedWord (.memory _) _ => .readMemory
  | .readByte (.io _) _ | .readAlignedWord (.io _) _ => .readIO
  | .writeByte (.memory _) _ | .writeAlignedWord (.memory _) _ => .writeMemory
  | .writeByte (.io _) _ | .writeAlignedWord (.io _) _ => .writeIO

inductive DataCycle {World : Type} (platform : OperandBus.Platform World) :
    RequestEpochInput.State World → BusAccess.Beat → Option StatusSignals.BusBits →
    RequestEpochInput.State World → Prop where
  | actual (before after : RequestEpochInput.State World) (beat : BusAccess.Beat)
      (step : RequestEpochInput.Step platform before (.response beat) [beat] after) :
      DataCycle platform before beat (output before.frame.bus.machine (dataKind beat)) after

/-- INTA cycle kinds are backed by actual first/second acknowledge responses,
including the real second type byte. Physical acknowledge T1/Tw/start-cycle
interlock binding is still OPEN, not replaced by this status certificate. -/
inductive AcknowledgeCycle {World : Type} (environment : InterruptLifecycle.Environment World) :
    InterruptLifecycle.State World → Option StatusSignals.BusBits → InterruptLifecycle.State World → Prop where
  | first (before after : InterruptLifecycle.State World)
      (step : InterruptLifecycle.Step environment before .firstAcknowledged after) :
      AcknowledgeCycle environment before (output before.machine .interruptAcknowledge) after
  | second (before after : InterruptLifecycle.State World) (vector : Byte)
      (step : InterruptLifecycle.Step environment before (.secondAcknowledged vector) after) :
      AcknowledgeCycle environment before (output before.machine .interruptAcknowledge) after

theorem fetch_has_actual_prefetch_response {World : Type} {platform : OperandBus.Platform World}
    {before after : RequestObservation.State World} {beats : List BusAccess.Beat}
    {bits : Option StatusSignals.BusBits} (cycle : FetchCycle platform before beats bits after) :
    PrefetchBus.Fetch platform before.frame.bus.machine before.frame.world beats after.frame.bus.machine after.frame.world := by
  cases cycle
  · apply PrefetchBus.Fetch.word <;> assumption
  · apply PrefetchBus.Fetch.initialOdd <;> assumption

theorem fetch_has_actual_new_start {World : Type} {platform : OperandBus.Platform World}
    {before after : RequestObservation.State World} {beats : List BusAccess.Beat}
    {bits : Option StatusSignals.BusBits} (cycle : FetchCycle platform before beats bits after) :
    RequestObservation.Step before (.control .busCycleStarted) (started before) := by
  cases cycle <;> assumption

theorem fetch_has_actual_cycle_completion {World : Type} {platform : OperandBus.Platform World}
    {before after : RequestObservation.State World} {beats : List BusAccess.Beat}
    {bits : Option StatusSignals.BusBits} (cycle : FetchCycle platform before beats bits after) :
    BusControl.Step (startBus before) before.inputs.hold .busCycleCompleted
      { before.frame.bus with cycleActive := false } none :=
  BusControl.Step.cycleCompleted (startBus before) before.inputs.hold rfl

theorem fetch_status_is_100 {World : Type} {platform : OperandBus.Platform World}
    {before after : RequestObservation.State World} {beats : List BusAccess.Beat}
    {bits : Option StatusSignals.BusBits} (cycle : FetchCycle platform before beats bits after)
    (maximum : before.frame.bus.machine.configuration = .maximum) : bits = some ⟨true, false, false⟩ := by
  cases cycle <;> simp [output, maximum, StatusSignals.busBits]

theorem minimum_fetch_has_no_maximum_status {World : Type} {platform : OperandBus.Platform World}
    {before after : RequestObservation.State World} {beats : List BusAccess.Beat}
    {bits : Option StatusSignals.BusBits} (cycle : FetchCycle platform before beats bits after)
    (minimum : before.frame.bus.machine.configuration = .minimum) : bits = none := by
  cases cycle <;> simp [output, minimum]

theorem fetch_keeps_actual_inputs_and_token {World : Type} {platform : OperandBus.Platform World}
    {before after : RequestObservation.State World} {beats : List BusAccess.Beat}
    {bits : Option StatusSignals.BusBits} (cycle : FetchCycle platform before beats bits after) :
    after.inputs = before.inputs ∧ after.awaiting = before.awaiting := by
  cases cycle <;> exact ⟨rfl, rfl⟩

theorem data_status_is_actual_classification {World : Type} {platform : OperandBus.Platform World}
    {before after : RequestEpochInput.State World} {beat : BusAccess.Beat}
    {bits : Option StatusSignals.BusBits} (cycle : DataCycle platform before beat bits after) :
    bits = output before.frame.bus.machine (dataKind beat) := by
  cases cycle
  rfl

theorem data_memory_read_status_101 {World : Type} {platform : OperandBus.Platform World}
    {before after : RequestEpochInput.State World} (address : Address) (value : Byte)
    {bits : Option StatusSignals.BusBits}
    (cycle : DataCycle platform before (.readByte (.memory address) value) bits after)
    (maximum : before.frame.bus.machine.configuration = .maximum) : bits = some ⟨true, false, true⟩ := by
  cases cycle
  simp [output, dataKind, maximum, StatusSignals.busBits]

theorem data_io_read_status_001 {World : Type} {platform : OperandBus.Platform World}
    {before after : RequestEpochInput.State World} (address : PortAddress) (value : Byte)
    {bits : Option StatusSignals.BusBits}
    (cycle : DataCycle platform before (.readByte (.io address) value) bits after)
    (maximum : before.frame.bus.machine.configuration = .maximum) : bits = some ⟨false, false, true⟩ := by
  cases cycle
  simp [output, dataKind, maximum, StatusSignals.busBits]

theorem data_memory_write_status_110 {World : Type} {platform : OperandBus.Platform World}
    {before after : RequestEpochInput.State World} (address : Address) (value : Byte)
    {bits : Option StatusSignals.BusBits}
    (cycle : DataCycle platform before (.writeByte (.memory address) value) bits after)
    (maximum : before.frame.bus.machine.configuration = .maximum) : bits = some ⟨true, true, false⟩ := by
  cases cycle
  simp [output, dataKind, maximum, StatusSignals.busBits]

theorem data_io_write_status_010 {World : Type} {platform : OperandBus.Platform World}
    {before after : RequestEpochInput.State World} (address : PortAddress) (value : Byte)
    {bits : Option StatusSignals.BusBits}
    (cycle : DataCycle platform before (.writeByte (.io address) value) bits after)
    (maximum : before.frame.bus.machine.configuration = .maximum) : bits = some ⟨false, true, false⟩ := by
  cases cycle
  simp [output, dataKind, maximum, StatusSignals.busBits]

theorem acknowledge_status_000 {World : Type} {environment : InterruptLifecycle.Environment World}
    {before after : InterruptLifecycle.State World} {bits : Option StatusSignals.BusBits}
    (cycle : AcknowledgeCycle environment before bits after)
    (maximum : before.machine.configuration = .maximum) : bits = some ⟨false, false, false⟩ := by
  cases cycle <;> simp [output, maximum, StatusSignals.busBits]

/- OPEN: a complete request-aware ReadBytes/refill/EU-consume global stream;
physical T1/Tw/T4 timing and S2/S1/S0 waveforms; HLT/passive typed status,
last-clock QS latch and source pin-order issue; S4/S3 actual segment binding;
full INTA-cycle start interlock; all instruction-family status composition.
Actual typed data response legality is supplied by its real Action/primitive
bridge, not by a caller-chosen BusKind. Source Table2-6 is printed2-30/PDF53. -/

end ActualCycleStatus
end SectorLisp.Intel8086

#print axioms SectorLisp.Intel8086.ActualCycleStatus.fetch_has_actual_prefetch_response
#print axioms SectorLisp.Intel8086.ActualCycleStatus.fetch_has_actual_new_start
#print axioms SectorLisp.Intel8086.ActualCycleStatus.fetch_has_actual_cycle_completion
#print axioms SectorLisp.Intel8086.ActualCycleStatus.fetch_status_is_100
#print axioms SectorLisp.Intel8086.ActualCycleStatus.minimum_fetch_has_no_maximum_status
#print axioms SectorLisp.Intel8086.ActualCycleStatus.fetch_keeps_actual_inputs_and_token
#print axioms SectorLisp.Intel8086.ActualCycleStatus.data_memory_read_status_101
#print axioms SectorLisp.Intel8086.ActualCycleStatus.data_io_read_status_001
#print axioms SectorLisp.Intel8086.ActualCycleStatus.data_memory_write_status_110
#print axioms SectorLisp.Intel8086.ActualCycleStatus.data_io_write_status_010
#print axioms SectorLisp.Intel8086.ActualCycleStatus.acknowledge_status_000
#print axioms SectorLisp.Intel8086.ActualCycleStatus.data_status_is_actual_classification
