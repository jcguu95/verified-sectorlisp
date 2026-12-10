import SectorLisp.Intel8086.State

namespace SectorLisp.Intel8086
namespace StatusSignals

inductive BusKind where
  | interruptAcknowledge | readIO | writeIO | halt
  | instructionFetch | readMemory | writeMemory | passive
  deriving DecidableEq, Repr

structure BusBits where
  s2 : Bool
  s1 : Bool
  s0 : Bool
  deriving DecidableEq, Repr

/-- Intel1979 printed2-30 Table2-6, in the printed S2,S1,S0 order. The global
bus controller must bind BusKind to its actual active cycle. -/
def busBits : BusKind → BusBits
  | .interruptAcknowledge => ⟨false, false, false⟩
  | .readIO => ⟨false, false, true⟩
  | .writeIO => ⟨false, true, false⟩
  | .halt => ⟨false, true, true⟩
  | .instructionFetch => ⟨true, false, false⟩
  | .readMemory => ⟨true, false, true⟩
  | .writeMemory => ⟨true, true, false⟩
  | .passive => ⟨true, true, true⟩

structure SegmentBits where
  s4 : Bool
  s3 : Bool
  deriving DecidableEq, Repr

/-- Table2-7: no segment is used for I/O or interrupt-vector addresses;
their status shares the CS encoding. This does not add a segment to those
address spaces. Actual memory/stack/string addressing supplies its own use. -/
def segmentBits : Option Segment → SegmentBits
  | some .es => ⟨false, false⟩
  | some .ss => ⟨false, true⟩
  | some .cs | none => ⟨true, false⟩
  | some .ds => ⟨true, true⟩

/-- Literal printed Table2-5 columns. The visually checked header is QS0,QS1
and assigns first-byte row0,1, reinitialized row1,0. These named columns are
kept separate from a silicon pin-order certificate; the physical label/order
consistency remains a source-audit obligation, rather than silently swapping
the header to match another convention. -/
structure QueueColumns where
  printedQS0 : Bool
  printedQS1 : Bool
  deriving DecidableEq, Repr

def queueColumns : QueueOperation → QueueColumns
  | .none => ⟨false, false⟩
  | .firstByte => ⟨false, true⟩
  | .reinitialized => ⟨true, false⟩
  | .subsequentByte => ⟨true, true⟩

structure MaximumStatus where
  bus : BusBits
  segment : SegmentBits
  s5 : Bool
  s6 : Bool
  s7 : Bool
  lastClockQueueColumns : QueueColumns

/-- S5 reflects IF; S6 is zero; spare S7 is undefined and supplied explicitly.
Queue status reports the LAST CLK cycle, not the current queue action. Timing
and the actual last-cycle latch are supplied by the global clock relation. -/
def maximumStatus (machine : Machine) (kind : BusKind) (used : Option Segment)
    (lastClockQueue : QueueOperation) (undefinedS7 : Bool) : Option MaximumStatus :=
  match machine.configuration with
  | .minimum => none
  | .maximum => some
      { bus := busBits kind
        segment := segmentBits used
        s5 := machine.arch.flags.interrupt
        s6 := false
        s7 := undefinedS7
        lastClockQueueColumns := queueColumns lastClockQueue }

theorem memory_read_status : busBits .readMemory = ⟨true, false, true⟩ := rfl

theorem unsegmented_status : segmentBits none = segmentBits (some .cs) := rfl

theorem printed_first_byte_columns : queueColumns .firstByte = ⟨false, true⟩ := rfl

theorem maximum_status_if (machine : Machine) (kind : BusKind) (used : Option Segment)
    (lastClockQueue : QueueOperation) (undefinedS7 : Bool)
    (maximum : machine.configuration = .maximum) :
    (maximumStatus machine kind used lastClockQueue undefinedS7).map MaximumStatus.s5 =
      some machine.arch.flags.interrupt := by
  simp [maximumStatus, maximum]

end StatusSignals
end SectorLisp.Intel8086

#print axioms SectorLisp.Intel8086.StatusSignals.memory_read_status
#print axioms SectorLisp.Intel8086.StatusSignals.unsegmented_status
#print axioms SectorLisp.Intel8086.StatusSignals.printed_first_byte_columns
#print axioms SectorLisp.Intel8086.StatusSignals.maximum_status_if
