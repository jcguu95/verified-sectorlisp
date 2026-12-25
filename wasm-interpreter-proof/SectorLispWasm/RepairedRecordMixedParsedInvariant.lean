import SectorLispWasm.RepairedRecordMixedEvalHeapInvariant
import SectorLispWasm.RepairedRecordEvalAtomWidth

namespace SectorLisp.WasmBridge.RepairedReader.SourceHeap

/-- Actual shipped outer READ and all18 original mixed-order named Eval derive
valid allocation history, result liveness, atom widths and a finite represented
result tree. The final finite name-space bound and existing exact named source
derivation remain explicit. This does not establish machine simulation or
whole-scope source annotation/certificate existence. -/
theorem record_parsed_source_invariants (world : X86.BiosWorld) {metadata : PrimitiveSourceMetadata}
    {parsed : AssemblyReader.ReaderState} {expression result : Ptr} {out : AssemblyLisp.EvalState}
    {readEvents evalEvents : List X86.BiosEvent} {cost : Nat} {after : SourceNames}
    (read : AssemblyReader.ReadFields browserReaderContext (InitialSource.reader world) parsed expression readEvents)
    (eval : RecordNamedEvalCost metadata parsed.eval expression (.atom 0) out result evalEvents cost
      (SourceNames.ofReader parsed) after) (limit : after.finish≤32768) :
    HeapInvariant out.data.heap out.data.next ∧ OldPtr out.data.next result ∧
    RecordWidthResult out result after ∧ (∃ value,Represents out.data.heap result value) := by
  have widths:=record_parsed_eval_atom_widths world read eval limit
  have initial : HeapInvariant (InitialSource.reader world).eval.data.heap
      (InitialSource.reader world).eval.data.next := empty_heapInvariant
  obtain ⟨raw,source,eq⟩:=read
  have parsedHeap : HeapInvariant parsed.eval.data.heap parsed.eval.data.next := by
    rw [eq]
    exact (read_invariant browserReaderContext source initial).1
  have parsedAtoms : AtomicAtoms parsed.eval := by
    rw [eq];exact record_atomic_atoms raw
  have resultHeap:=RecordMixedHeap.eval_heap metadata (record_named_eval_original eval)
    parsedHeap parsedAtoms (show OldPtr parsed.eval.data.next (.atom 0) from True.intro)
  exact ⟨resultHeap.valid,resultHeap.live,widths,heapInvariant_represents resultHeap.valid resultHeap.live⟩

end SectorLisp.WasmBridge.RepairedReader.SourceHeap
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.record_parsed_source_invariants
