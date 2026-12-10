import SectorLisp.Intel8086.FetchInstructionExecution

namespace SectorLisp.Intel8086
namespace FetchInitialCursorAnchor

/-- A real initial fetch boundary must be empty AND have the BIU cursor at
current architectural IP. Empty bytes alone permit fetching at a wrong offset.
This leaves the old byte-provenance certificate and all old evidence unchanged. -/
structure Initial {World : Type} (state : RequestObservation.State World) : Prop where
  empty : state.frame.bus.machine.prefetch.bytes = []
  atIP : state.frame.bus.machine.prefetch.nextOffset = state.frame.bus.machine.arch.ip

/-- The EU queue head cursor, not necessarily arch.IP during instruction
consumption. Offsets use 16-bit modular addition, including wraparound. -/
def FromHead (head : Word) (machine : Machine) : Prop :=
  machine.prefetch.nextOffset = head + BitVec.ofNat 16 machine.prefetch.bytes.length

def AtBoundary (machine : Machine) : Prop := FromHead machine.arch.ip machine

theorem initial_has_boundary_cursor {World : Type} {state : RequestObservation.State World}
    (initial : Initial state) : AtBoundary state.frame.bus.machine := by
  simpa [AtBoundary, FromHead, initial.empty] using initial.atIP

theorem initial_keeps_old_byte_history {World : Type} {platform : OperandBus.Platform World}
    {profiles : ExecutionData.Profiles} {state : RequestObservation.State World}
    (initial : Initial state) : FetchInstructionExecution.QueueHistory platform profiles state :=
  FetchInstructionExecution.QueueHistory.empty state initial.empty

/-- Minimal drop-in wrapper for an actual first instruction parse. It does
not replace parser/platform evidence or change the old Parsed interface. -/
structure InitialParsed {World : Type} (platform : OperandBus.Platform World)
    (before after : RequestObservation.State World) extends FetchDecodeStream.Parsed platform before after where
  initial : Initial before

theorem empty_cursor_mismatch_is_not_initial {World : Type} {state : RequestObservation.State World}
    (wrong : state.frame.bus.machine.prefetch.nextOffset ≠ state.frame.bus.machine.arch.ip) :
    ¬Initial state := fun initial => wrong initial.atIP

theorem reset_refetch_has_initial_cursor {World : Type} (state : RequestObservation.State World) :
    Initial { state with frame := { state.frame with bus := { state.frame.bus with
      machine := Prefetch.reinitialize state.frame.bus.machine } } } := ⟨rfl, rfl⟩

/- OPEN: complete anchored causal history and dispatcher substitution;
fetch/consume cursor algebra, actual data-history preservation, and actual
sequential/branch retirement correspondence must be proved before treating
AtBoundary as invariant. In particular consume keeps arch.IP unchanged, so
AtBoundary is NOT an invariant inside a multi-byte instruction read. -/
end FetchInitialCursorAnchor
end SectorLisp.Intel8086

#print axioms SectorLisp.Intel8086.FetchInitialCursorAnchor.initial_has_boundary_cursor
#print axioms SectorLisp.Intel8086.FetchInitialCursorAnchor.initial_keeps_old_byte_history
#print axioms SectorLisp.Intel8086.FetchInitialCursorAnchor.empty_cursor_mismatch_is_not_initial
#print axioms SectorLisp.Intel8086.FetchInitialCursorAnchor.reset_refetch_has_initial_cursor
