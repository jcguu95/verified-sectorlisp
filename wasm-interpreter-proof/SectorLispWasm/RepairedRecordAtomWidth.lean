import SectorLispWasm.RepairedRecordHeapInvariant
import SectorLispWasm.RepairedPrintResultWidth

namespace SectorLisp.WasmBridge.RepairedReader.SourceHeap
open SlispCompiler.Wasm

/-- Only atoms impose an AX-width duty; cell liveness and resource bounds are separate. -/
def AtomWidth : Ptr → Prop
  | .atom symbol => symbol<32768
  | .cell _ => True

def HeapAtomWidths (heap : Heap) : Prop :=
  ∀ index p q, heap index=some (p,q) → AtomWidth p ∧ AtomWidth q

def AtomicFieldWidths (st : AssemblyLisp.EvalState) : Prop :=
  ∀ symbol p q, st.atomicFields symbol=some (p,q) →
    symbol<32768 ∧ PrintResultFits p ∧ PrintResultFits q

/-- Defined refreshed atomic fields supply their own key and child widths,
from the actual unsigned record half-words, without an extra width premise. -/
theorem record_atomic_field_widths (reader : AssemblyReader.ReaderState) :
    AtomicFieldWidths (AssemblyReader.refreshFields reader).eval := by
  intro symbol p q found
  change AssemblyReader.recordAtomicFields reader.records symbol=some (p,q) at found
  unfold AssemblyReader.recordAtomicFields at found
  split at found
  · rename_i width
    cases found
    exact ⟨by omega,width.2.1,width.2.2⟩
  · contradiction

theorem print_fits_of_old_ptr {next : Nat} {p : Ptr}
    (live : OldPtr next p) (atoms : AtomWidth p) (space : next≤8192) : PrintResultFits p := by
  cases p with
  | atom symbol => exact atoms
  | cell index => change index<next at live;change index<8192;omega

/-- Any source fetch supplies canonically narrowed children when the source
heap's atom widths and its concrete live-cell bound hold. This applies to all
fetches used by Eval/Evlis/Evcon/Apply, not one particular builtin example. -/
theorem fetch_result_widths {st : AssemblyLisp.EvalState} {pointer p q : Ptr}
    (valid : HeapInvariant st.data.heap st.data.next) (heapWidths : HeapAtomWidths st.data.heap)
    (fieldWidths : AtomicFieldWidths st) (space : st.data.next≤8192)
    (found : AssemblyLisp.fetch st pointer=some (p,q)) : PrintResultFits p ∧ PrintResultFits q := by
  cases pointer with
  | atom symbol => exact (fieldWidths symbol p q found).2
  | cell index =>
    have widths:=heapWidths index p q found
    have live:=fields_live valid found
    exact ⟨print_fits_of_old_ptr live.2.1 widths.1 space,
      print_fits_of_old_ptr live.2.2 widths.2 space⟩

end SectorLisp.WasmBridge.RepairedReader.SourceHeap
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.record_atomic_field_widths
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.fetch_result_widths
