import SectorLisp.Intel8086.ActualCycleStatus
import SectorLisp.Intel8086.RequestRunControl

namespace SectorLisp.Intel8086
namespace FetchDecodeStream

inductive Event where
  | administrative (event : RequestObservation.Event)
  | fetched (beats : List BusAccess.Beat) (status : Option StatusSignals.BusBits)
  | consumed (first : Bool) (value : Byte)

def consume {World : Type} (before : RequestObservation.State World)
    (first : Bool) (tail : List Byte) : RequestObservation.State World :=
  { before with frame := { before.frame with bus := { before.frame.bus with
      machine := Prefetch.consume before.frame.bus.machine tail (PrefetchBus.consumeOperation first) } } }

/-- Actual refill and EU queue-head consumption. Fetch events ONLY come from
ActualCycleStatus.FetchCycle; a data memory-read beat cannot be relabelled as
fetch. No read-byte list is accepted without this actual causal history.
Previously queued input still needs provenance from prior execution; the
EmptyParsed bridge below requires no caller-supplied initial queue bytes. -/
inductive ReadBytes {World : Type} (platform : OperandBus.Platform World) :
    Bool → RequestObservation.State World → List Event → List Byte →
    RequestObservation.State World → Prop where
  | done (first : Bool) (state : RequestObservation.State World) :
      ReadBytes platform first state [] [] state
  | administrative (first : Bool) (before middle after : RequestObservation.State World)
      (event : RequestObservation.Event) (events : List Event) (bytes : List Byte)
      (running : before.frame.bus.machine.mode = .running)
      (allowed : RequestRunControl.Administrative event)
      (actual : RequestObservation.Step before event middle)
      (rest : ReadBytes platform first middle events bytes after) :
      ReadBytes platform first before (.administrative event :: events) bytes after
  | fetch (first : Bool) (before middle after : RequestObservation.State World)
      (beats : List BusAccess.Beat) (status : Option StatusSignals.BusBits)
      (events : List Event) (bytes : List Byte)
      (actual : ActualCycleStatus.FetchCycle platform before beats status middle)
      (rest : ReadBytes platform first middle events bytes after) :
      ReadBytes platform first before (.fetched beats status :: events) bytes after
  | consumed (first : Bool) (before after : RequestObservation.State World)
      (value : Byte) (tail bytes : List Byte) (events : List Event)
      (running : before.frame.bus.machine.mode = .running) (low : before.inputs.reset = false)
      (head : before.frame.bus.machine.prefetch.bytes = value :: tail)
      (rest : ReadBytes platform false (consume before first tail) events bytes after) :
      ReadBytes platform first before (.consumed first value :: events) (value :: bytes) after

/-- Every decode result, including needMore/invalid/undocumented, is the real
canonical function on exactly the actually consumed bytes. This relation
makes no universal assumption that an input stream decodes successfully. -/
inductive Result {World : Type} (platform : OperandBus.Platform World)
    (before : RequestObservation.State World) : List Event → DecodeResult →
    RequestObservation.State World → Prop where
  | actual (after : RequestObservation.State World) (events : List Event) (bytes : List Byte)
      (read : ReadBytes platform true before events bytes after) :
      Result platform before events (decode bytes) after

structure Parsed {World : Type} (platform : OperandBus.Platform World)
    (before after : RequestObservation.State World) where
  events : List Event
  bytes : List Byte
  decoded : Decoded
  read : ReadBytes platform true before events bytes after
  actualParse : decode bytes = .ok decoded
  exhausted : decoded.remaining = []

/-- Narrow fetch-to-decoder bridge with no unproved initial byte provenance.
Unconsumed fetched bytes stay in the actual queue. Exhaustion refers to bytes
EU has consumed for THIS instruction, not to all bytes fetched by the BIU. -/
structure EmptyParsed {World : Type} (platform : OperandBus.Platform World)
    (before after : RequestObservation.State World) extends Parsed platform before after where
  emptyInitialQueue : before.frame.bus.machine.prefetch.bytes = []

def consumedBytes : List Event → List Byte
  | [] => []
  | .consumed _ value :: events => value :: consumedBytes events
  | .administrative _ :: events | .fetched _ _ :: events => consumedBytes events

theorem bytes_are_actual_queue_consumptions {World : Type} {platform : OperandBus.Platform World}
    {first : Bool} {before after : RequestObservation.State World} {events : List Event} {bytes : List Byte}
    (read : ReadBytes platform first before events bytes after) : bytes = consumedBytes events := by
  induction read <;> simp_all only [consumedBytes]

theorem consume_keeps_world_inputs_token {World : Type} (before : RequestObservation.State World)
    (first : Bool) (tail : List Byte) :
    (consume before first tail).frame.world = before.frame.world ∧
    (consume before first tail).inputs = before.inputs ∧
    (consume before first tail).awaiting = before.awaiting := ⟨rfl, rfl, rfl⟩

theorem consume_retains_exact_queue_tail {World : Type} (before : RequestObservation.State World)
    (first : Bool) (tail : List Byte) :
    (consume before first tail).frame.bus.machine.prefetch.bytes = tail := rfl

/-- Universal metadata correspondence for actual canonical decode success.
Raw prefixes come from the real prefix scanner; LEN comes from the consumed
input length minus the actual parser remainder. No caller LEN or prefix list
is trusted, and no selected test input substitutes for this theorem. -/
theorem decode_success_metadata (bytes : List Byte) (result : Decoded)
    (success : decode bytes = .ok result) :
    result.rawPrefixes = (Decode.prefixes bytes.length [] bytes).1 ∧
    result.length = bytes.length - result.remaining.length ∧
    result.prefixAssessment = assessPrefixes result.rawPrefixes := by
  cases prefixEq : Decode.prefixes bytes.length [] bytes with
  | mk raw body =>
      cases instructionEq : Decode.instruction body with
      | error errorCode =>
          simp only [decode, prefixEq, instructionEq] at success
          change (Except.error errorCode : DecodeResult) = Except.ok result at success
          cases success
      | ok pair =>
          rcases pair with ⟨instruction, remaining⟩
          simp only [decode, prefixEq, instructionEq] at success
          change (if h : instruction.WellFormed then
              Except.ok ({ rawPrefixes := raw, prefixAssessment := assessPrefixes raw, instruction := instruction, formValid := h, length := bytes.length - remaining.length, remaining := remaining } : Decoded)
            else Except.error (DecodeError.invalidForm "instruction form violates documented operand restrictions")) =
              Except.ok result at success
          by_cases valid : instruction.WellFormed
          · let expected : Decoded :=
              { rawPrefixes := raw
                prefixAssessment := assessPrefixes raw
                instruction := instruction
                formValid := valid
                length := bytes.length - remaining.length
                remaining := remaining }
            have okEq : (Except.ok expected : DecodeResult) = Except.ok result := by
              simpa only [dif_pos valid, expected] using success
            have same : expected = result := Except.ok.inj okEq
            rw [← same]
            simp [expected, prefixEq]
          · simp only [dif_neg valid] at success
            cases success

theorem parsed_length_is_exact_consumed_count {World : Type} {platform : OperandBus.Platform World}
    {before after : RequestObservation.State World} (parsed : Parsed platform before after) :
    parsed.decoded.length = parsed.bytes.length := by
  have length := (decode_success_metadata parsed.bytes parsed.decoded parsed.actualParse).2.1
  rw [parsed.exhausted, List.length_nil, Nat.sub_zero] at length
  exact length

theorem parsed_prefixes_are_actual_scan {World : Type} {platform : OperandBus.Platform World}
    {before after : RequestObservation.State World} (parsed : Parsed platform before after) :
    parsed.decoded.rawPrefixes = (Decode.prefixes parsed.bytes.length [] parsed.bytes).1 :=
  (decode_success_metadata parsed.bytes parsed.decoded parsed.actualParse).1

theorem parsed_bytes_are_actual_events {World : Type} {platform : OperandBus.Platform World}
    {before after : RequestObservation.State World} (parsed : Parsed platform before after) :
    parsed.bytes = consumedBytes parsed.events := bytes_are_actual_queue_consumptions parsed.read

theorem parsed_form_is_actual_decode_valid {World : Type} {platform : OperandBus.Platform World}
    {before after : RequestObservation.State World} (parsed : Parsed platform before after) :
    parsed.decoded.instruction.WellFormed := decode_success_wellFormed _ _ parsed.actualParse

theorem parsed_is_actual_result {World : Type} {platform : OperandBus.Platform World}
    {before after : RequestObservation.State World} (parsed : Parsed platform before after) :
    Result platform before parsed.events (.ok parsed.decoded) after := by
  rw [← parsed.actualParse]
  exact Result.actual after parsed.events parsed.bytes parsed.read

/- OPEN: prior nonempty initial queue provenance, universal ReadBytes
register/IP/segment preservation, and replacement of legacy ExecutionData.
Parsed in ordinary/REP/fault starts with this input-aware stream. The legacy
ReadBytes lacks administrative input events; it must not be obtained by
silently erasing NMI/owner/pending state changes. Exact instruction/manual
Decode correctness, incremental needMore continuation, physical fetch clocks
and QS waveforms remain OPEN. This is an actual fetch-to-canonical-decoder
bridge, not a proof that arbitrary binaries belong to documented instructions. -/

end FetchDecodeStream
end SectorLisp.Intel8086

#print axioms SectorLisp.Intel8086.FetchDecodeStream.bytes_are_actual_queue_consumptions
#print axioms SectorLisp.Intel8086.FetchDecodeStream.consume_keeps_world_inputs_token
#print axioms SectorLisp.Intel8086.FetchDecodeStream.consume_retains_exact_queue_tail
#print axioms SectorLisp.Intel8086.FetchDecodeStream.decode_success_metadata
#print axioms SectorLisp.Intel8086.FetchDecodeStream.parsed_length_is_exact_consumed_count
#print axioms SectorLisp.Intel8086.FetchDecodeStream.parsed_prefixes_are_actual_scan
#print axioms SectorLisp.Intel8086.FetchDecodeStream.parsed_bytes_are_actual_events
#print axioms SectorLisp.Intel8086.FetchDecodeStream.parsed_form_is_actual_decode_valid
#print axioms SectorLisp.Intel8086.FetchDecodeStream.parsed_is_actual_result
