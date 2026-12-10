import SectorLisp.Intel8086.FetchInitialCursorAnchor

namespace SectorLisp.Intel8086
namespace FetchCursorPhaseProofs
open FetchInitialCursorAnchor

private theorem count_add (head : Word) (n m : Nat) :
    (head + BitVec.ofNat 16 n) + BitVec.ofNat 16 m = head + BitVec.ofNat 16 (n + m) := by
  simp only [BitVec.ofNat_add, BitVec.add_assoc]

theorem word_fetch_keeps_head {World : Type} (head : Word) (platform : OperandBus.Platform World)
    (machine : Machine) (world : World) (value : Word) (cursor : FromHead head machine) :
    FromHead head (PrefetchBus.appendWord platform machine world value) := by
  simp only [FromHead, PrefetchBus.appendWord, List.length_append, List.length_cons, List.length_nil]
  unfold FromHead at cursor
  rw [cursor]
  exact count_add head machine.prefetch.bytes.length 2

theorem odd_fetch_keeps_head {World : Type} (head : Word) (platform : OperandBus.Platform World)
    (machine : Machine) (world : World) (value : Byte) (cursor : FromHead head machine) :
    FromHead head (PrefetchBus.appendOddByte platform machine world value) := by
  simp only [FromHead, PrefetchBus.appendOddByte, List.length_append, List.length_cons, List.length_nil]
  unfold FromHead at cursor
  rw [cursor]
  exact count_add head machine.prefetch.bytes.length 1

/-- Consume advances the logical queue head, while arch.IP stays at the
instruction start. Requiring AtBoundary after every consume is incorrect. -/
theorem consume_advances_logical_head (head : Word) (machine : Machine) (value : Byte)
    (tail : List Byte) (operation : QueueOperation)
    (queueHead : machine.prefetch.bytes = value :: tail) (cursor : FromHead head machine) :
    FromHead (head + 1) (Prefetch.consume machine tail operation) := by
  unfold FromHead at cursor ⊢
  change machine.prefetch.nextOffset = (head + 1) + BitVec.ofNat 16 tail.length
  rw [queueHead] at cursor
  simp only [List.length_cons] at cursor
  calc
    machine.prefetch.nextOffset = head + BitVec.ofNat 16 (tail.length + 1) := cursor
    _ = head + BitVec.ofNat 16 (1 + tail.length) := by rw [Nat.add_comm tail.length 1]
    _ = (head + 1) + BitVec.ofNat 16 tail.length := (count_add head 1 tail.length).symm

private theorem actual_bus_queue {before after : BusControl.State} {hold : Bool}
    {event : BusControl.Event} {cause : Option InterruptControl.Cause}
    (actual : BusControl.Step before hold event after cause) :
    after.machine.prefetch = before.machine.prefetch := by cases actual <;> rfl

private theorem actual_observation_queue {World : Type}
    {before after : RequestObservation.State World} {event : RequestObservation.Event}
    (actual : RequestObservation.Step before event after) :
    after.frame.bus.machine.prefetch = before.frame.bus.machine.prefetch := by
  cases actual with
  | observed => rfl
  | maximum => rfl
  | minimum => rfl
  | control => apply actual_bus_queue; assumption

private theorem actual_fetch_cursor {World : Type} {platform : OperandBus.Platform World}
    {before after : RequestObservation.State World} {beats : List BusAccess.Beat}
    {status : Option StatusSignals.BusBits} {head : Word}
    (actual : ActualCycleStatus.FetchCycle platform before beats status after)
    (cursor : FromHead head before.frame.bus.machine) : FromHead head after.frame.bus.machine := by
  cases actual
  · exact word_fetch_keeps_head _ _ _ _ _ cursor
  · exact odd_fetch_keeps_head _ _ _ _ _ cursor

/-- Universal phase-aware tracking for the true typed fetch/admin/queue-head
stream. No expected read bytes, free memory reads or future success is used. -/
theorem actual_read_tracks_consumed_count {World : Type} {platform : OperandBus.Platform World}
    {first : Bool} {before after : RequestObservation.State World}
    {events : List FetchDecodeStream.Event} {bytes : List Byte} (head : Word)
    (read : FetchDecodeStream.ReadBytes platform first before events bytes after)
    (cursor : FromHead head before.frame.bus.machine) :
    FromHead (head + BitVec.ofNat 16 bytes.length) after.frame.bus.machine := by
  refine FetchDecodeStream.ReadBytes.rec
    (motive := fun _ before _ bytes after _ => ∀ head,
      FromHead head before.frame.bus.machine →
      FromHead (head + BitVec.ofNat 16 bytes.length) after.frame.bus.machine) ?_ ?_ ?_ ?_ read head cursor
  · intro first state head cursor
    simpa using cursor
  · intro first before middle after event events bytes running allowed actual rest ih head cursor
    have nextCursor : FromHead head middle.frame.bus.machine := by
      unfold FromHead at cursor ⊢
      rw [actual_observation_queue actual]
      exact cursor
    exact ih head nextCursor
  · intro first before middle after beats status events bytes actual rest ih head cursor
    exact ih head (actual_fetch_cursor actual cursor)
  · intro first before after value tail bytes events running low queueHead rest ih head cursor
    have shifted : FromHead (head + 1) (FetchDecodeStream.consume before first tail).frame.bus.machine :=
      consume_advances_logical_head head before.frame.bus.machine value tail
        (PrefetchBus.consumeOperation first) queueHead cursor
    have finalCursor := ih (head + 1) shifted
    have sameHead : (head + 1) + BitVec.ofNat 16 bytes.length =
        head + BitVec.ofNat 16 (bytes.length + 1) := by
      simpa only [Nat.add_comm 1 bytes.length, show BitVec.ofNat 16 1 = (1 : Word) from rfl]
        using count_add head 1 bytes.length
    rw [sameHead] at finalCursor
    exact finalCursor

/-- During parse, cursor points past consumedCount PLUS the queued suffix,
not merely IP+queueLength. At retirement the actual sequential next-IP absorbs
consumedCount; a taken transfer instead flushes/reanchors. -/
theorem actual_parsed_cursor {World : Type} {platform : OperandBus.Platform World}
    {before after : RequestObservation.State World} (parsed : FetchDecodeStream.Parsed platform before after)
    (cursor : AtBoundary before.frame.bus.machine) :
    after.frame.bus.machine.prefetch.nextOffset = before.frame.bus.machine.arch.ip +
      BitVec.ofNat 16 (parsed.bytes.length + after.frame.bus.machine.prefetch.bytes.length) := by
  have reached := actual_read_tracks_consumed_count before.frame.bus.machine.arch.ip parsed.read cursor
  unfold FromHead at reached
  exact reached.trans (count_add before.frame.bus.machine.arch.ip parsed.bytes.length
    after.frame.bus.machine.prefetch.bytes.length)

theorem actual_data_step_keeps_queue {World : Type} {platform : OperandBus.Platform World}
    {before after : RequestEpochInput.State World} {event : RequestEpochInput.Event} {beats : List BusAccess.Beat}
    (actual : RequestEpochInput.Step platform before event beats after) :
    after.frame.bus.machine.prefetch = before.frame.bus.machine.prefetch := by
  cases actual with
  | arbitration => exact actual_observation_queue (by assumption)
  | response =>
      have preserved := actual_bus_queue (by assumption)
      exact preserved
  | reset => rfl

theorem actual_data_history_keeps_queue {World : Type} {platform : OperandBus.Platform World}
    {before after : RequestEpochInput.State World} {events : List RequestEpochInput.Event}
    {beats : List BusAccess.Beat} (history : RequestEpochInput.Steps platform before events beats after) :
    after.frame.bus.machine.prefetch = before.frame.bus.machine.prefetch := by
  induction history with
  | refl => rfl
  | next step rest ih => exact ih.trans (actual_data_step_keeps_queue step)

/-- Every real taken-transfer retirement uses the canonical reinitialize and
therefore anchors at the NEW architectural IP, including same-target jumps. -/
theorem actual_flush_reanchors (instruction : Instruction) (original completed : Machine)
    (sampling : Retirement.TrapSampling) (flush : Retirement.needsQueueReset instruction original.arch = true) :
    AtBoundary (Retirement.finishData instruction original completed .completed sampling) := by
  simp [AtBoundary, FromHead, Retirement.finishData, flush, Prefetch.reinitialize]

theorem actual_nonflush_keeps_boundary (instruction : Instruction) (original completed : Machine)
    (sampling : Retirement.TrapSampling) (notFlush : Retirement.needsQueueReset instruction original.arch = false)
    (cursor : AtBoundary completed) :
    AtBoundary (Retirement.finishData instruction original completed .completed sampling) := by
  simpa [AtBoundary, FromHead, Retirement.finishData, notFlush] using cursor

/-- Narrow sequential bridge: the data queue is preserved by TRUE history;
actual next-IP is a family correspondence obligation, not a desired machine.
The parser theorem fixes LEN to the actual consumed count. This lemma does
not assert that every nonflush instruction has sequential IP (e.g. CS loads
and separately reviewed control families remain explicit obligations). -/
theorem sequential_data_cursor {World : Type} {platform : OperandBus.Platform World}
    {before consumed : RequestObservation.State World} (parsed : FetchDecodeStream.Parsed platform before consumed)
    (cursor : AtBoundary before.frame.bus.machine) (raw : RawPrefixes)
    {dataEnd : RequestEpochInput.State World} {events : List RequestEpochInput.Event} {beats : List BusAccess.Beat}
    (history : RequestEpochInput.Steps platform (FetchInstructionExecution.beginData consumed raw) events beats dataEnd)
    (actualArch : ArchitecturalState)
    (sequentialIP : actualArch.ip = before.frame.bus.machine.arch.ip + BitVec.ofNat 16 parsed.decoded.length) :
    FromHead actualArch.ip dataEnd.frame.bus.machine := by
  have queue := actual_data_history_keeps_queue history
  have reached := actual_parsed_cursor parsed cursor
  have length := FetchDecodeStream.parsed_length_is_exact_consumed_count parsed
  unfold FromHead
  rw [queue, sequentialIP, length]
  change consumed.frame.bus.machine.prefetch.nextOffset =
    (before.frame.bus.machine.arch.ip + BitVec.ofNat 16 parsed.bytes.length) +
      BitVec.ofNat 16 consumed.frame.bus.machine.prefetch.bytes.length
  exact reached.trans (count_add before.frame.bus.machine.arch.ip parsed.bytes.length
    consumed.frame.bus.machine.prefetch.bytes.length).symm

/- OPEN: integrate Initial and phase-aware History into all current dispatcher
seeds; prove sequentialIP from each actual typed Action, conditional branches,
CS loads, REP/WAIT completion and interrupt/IRET paths. RESET release uses its
existing firstFetch anchor. Physical clocks/QS and complete typed family
semantics remain independent obligations; old QueueHistory evidence is intact. -/
end FetchCursorPhaseProofs
end SectorLisp.Intel8086

#print axioms SectorLisp.Intel8086.FetchCursorPhaseProofs.word_fetch_keeps_head
#print axioms SectorLisp.Intel8086.FetchCursorPhaseProofs.odd_fetch_keeps_head
#print axioms SectorLisp.Intel8086.FetchCursorPhaseProofs.consume_advances_logical_head
#print axioms SectorLisp.Intel8086.FetchCursorPhaseProofs.actual_read_tracks_consumed_count
#print axioms SectorLisp.Intel8086.FetchCursorPhaseProofs.actual_parsed_cursor
#print axioms SectorLisp.Intel8086.FetchCursorPhaseProofs.actual_data_history_keeps_queue
#print axioms SectorLisp.Intel8086.FetchCursorPhaseProofs.actual_flush_reanchors
#print axioms SectorLisp.Intel8086.FetchCursorPhaseProofs.actual_nonflush_keeps_boundary
#print axioms SectorLisp.Intel8086.FetchCursorPhaseProofs.sequential_data_cursor
