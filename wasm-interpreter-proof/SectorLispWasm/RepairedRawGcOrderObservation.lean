import SectorLispWasm.RepairedRawGcFetchCorrespondence
import SectorLispWasm.RepairedRawMixedGcCompaction

namespace SectorLisp.WasmBridge.RawGcBoundary.OrderObservation

/-- An old opaque cell points into the compacted region. This is admitted by
    the raw finite collector contract, which does not require old-prefix closure. -/
def sourceHeap : Heap := fun a =>
  if a=0 then some (.cell 1,.atom 0) else
  if a=1 then some (.atom 1,.atom 0) else
  if a=2 then some (.atom 2,.atom 0) else
  if a=3 then some (.cell 1,.cell 2) else none

def carResult : CopyResult :=
  ⟨write (write (write sourceHeap 4 (.atom 1,.atom 0)) 5 (.atom 2,.atom 0))
    6 (.cell 4,.cell 5),7,.cell 6⟩

def cdrResult : CopyResult :=
  ⟨write (write (write sourceHeap 4 (.atom 2,.atom 0)) 5 (.atom 1,.atom 0))
    6 (.cell 5,.cell 4),7,.cell 6⟩

def carHeap : Heap := C.compactHeap carResult.heap 1 4 3

def cdrHeap : Heap := C.compactHeap cdrResult.heap 1 4 3

/-- Both original traversal orders are genuine finite source GC executions. -/
theorem car_first_runs : LogicalGc sourceHeap 1 sourceHeap 4 (.cell 3) carResult := by
  exact .carFirst (by decide) rfl
    (.carFirst (by decide) rfl (.atom _ _ _) (.atom _ _ _))
    (.carFirst (by decide) rfl (.atom _ _ _) (.atom _ _ _))

theorem cdr_first_runs : LogicalGc sourceHeap 1 sourceHeap 4 (.cell 3) cdrResult := by
  exact .cdrFirst (by decide) rfl
    (.carFirst (by decide) rfl (.atom _ _ _) (.atom _ _ _))
    (.carFirst (by decide) rfl (.atom _ _ _) (.atom _ _ _))

/-- The same original source/root has two permitted compacted heaps, with
    identical frontier and root identity. -/
theorem both_collections_run :
    C.HeapCollect 1 sourceHeap 4 (.cell 3) carHeap 4 (.cell 3) ∧
    C.HeapCollect 1 sourceHeap 4 (.cell 3) cdrHeap 4 (.cell 3) :=
  ⟨.run car_first_runs,.run cdr_first_runs⟩

/-- The old cell's field remains identical, but dereferencing that fixed field
    observes different atoms under the two permitted orders. New-node bijection
    alone therefore cannot establish old-field/recursive fetch correspondence. -/
theorem old_field_observation_differs :
    carHeap 0=some (.cell 1,.atom 0) ∧ cdrHeap 0=some (.cell 1,.atom 0) ∧
    carHeap 1=some (.atom 1,.atom 0) ∧ cdrHeap 1=some (.atom 2,.atom 0) ∧
    carHeap 1≠cdrHeap 1 := by decide

/-- The example fails precisely the old-prefix closure duty; it does not
    refute theorems which explicitly assume that duty or initialized reachability. -/
theorem source_not_old_closed : ¬OldClosed sourceHeap 1 := by
  intro closed
  have fields:=closed 0 (.cell 1) (.atom 0) (by decide) rfl
  have bad := fields.1
  change 1<1 at bad
  omega

end SectorLisp.WasmBridge.RawGcBoundary.OrderObservation
#print axioms SectorLisp.WasmBridge.RawGcBoundary.OrderObservation.car_first_runs
#print axioms SectorLisp.WasmBridge.RawGcBoundary.OrderObservation.cdr_first_runs
#print axioms SectorLisp.WasmBridge.RawGcBoundary.OrderObservation.both_collections_run
#print axioms SectorLisp.WasmBridge.RawGcBoundary.OrderObservation.old_field_observation_differs
#print axioms SectorLisp.WasmBridge.RawGcBoundary.OrderObservation.source_not_old_closed
