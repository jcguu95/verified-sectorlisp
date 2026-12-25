import SectorLispWasm.RepairedRecordPrimitiveCost
import SectorLispWasm.RepairedPrimitiveHeapInvariant

namespace SectorLisp.WasmBridge.RepairedReader.SourceHeap

/-- Every defined corrected record field is atom-valued by its exact unsigned
half-word decoder; this does not cover raw cell or invalid field behavior. -/
theorem record_atomic_atoms (reader : AssemblyReader.ReaderState) :
    AtomicAtoms (AssemblyReader.refreshFields reader).eval := by
  intro symbol p q found
  change AssemblyReader.recordAtomicFields reader.records symbol=some (p,q) at found
  simp only [AssemblyReader.recordAtomicFields] at found
  split at found
  · cases found;exact ⟨_,_,rfl,rfl⟩
  · contradiction

/-- Corrected READ derives the full finite heap facts from the existing parser
and derives atom-valuedness from the refreshed physical record map. It does not
assert that the new atomic map equals the old map. -/
theorem primitive_record_read_heap (metadata : PrimitiveSourceMetadata)
    {st out : AssemblyLisp.EvalState} {arguments first environment result : Ptr}
    {events : List X86.BiosEvent}
    (source : (recordPrimitiveEffects metadata).read st arguments first environment out result events)
    (valid : HeapInvariant st.data.heap st.data.next) :
    HeapInvariant out.data.heap out.data.next ∧ OldPtr out.data.next result ∧
    Extends st.data.heap out.data.heap ∧ st.data.next≤out.data.next ∧ AtomicAtoms out := by
  obtain ⟨reader,final,boundary,initial,finalEq,read⟩:=source
  obtain ⟨parsed,read,rfl⟩:=read
  have readerValid : HeapInvariant reader.eval.data.heap reader.eval.data.next := by
    rw [initial];exact valid
  obtain ⟨after,live,extension,order⟩:=read_invariant browserReaderContext read readerValid
  have finalFacts : HeapInvariant (AssemblyReader.refreshFields parsed).eval.data.heap
      (AssemblyReader.refreshFields parsed).eval.data.next ∧
      OldPtr (AssemblyReader.refreshFields parsed).eval.data.next result ∧
      Extends reader.eval.data.heap (AssemblyReader.refreshFields parsed).eval.data.heap ∧
      reader.eval.data.next≤(AssemblyReader.refreshFields parsed).eval.data.next ∧
      AtomicAtoms (AssemblyReader.refreshFields parsed).eval :=
    ⟨after,live,extension,order,record_atomic_atoms parsed⟩
  simpa only [initial,finalEq] using finalFacts

end SectorLisp.WasmBridge.RepairedReader.SourceHeap
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.record_atomic_atoms
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.primitive_record_read_heap
