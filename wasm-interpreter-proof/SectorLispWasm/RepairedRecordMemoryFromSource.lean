import SectorLispWasm.RepairedRecordWordEncoding
import SectorLispWasm.EvalMemory

namespace SectorLisp.WasmBridge.RepairedReader.SourceHeap
open Wasm SlispCompiler.Wasm

/-- Exact physical atom-record contents and their protected address domain.
Pointer encoding is derived separately from the source field widths. -/
def AtomRecordsStored (st : AssemblyLisp.EvalState) (memory : Memory) : Prop :=
  ∀ symbol p q, st.atomicFields symbol = some (p,q) →
    symbol + 3 < 32768 ∧ halfAt memory symbol = runtimeWord p ∧
      halfAt memory (symbol+2) = runtimeWord q

/-- Construct all six lookup-memory fields from source allocation history,
atom widths and physical storage/layout. No callee or encoded-pointer
hypothesis is required. Physical storage is still an explicit invariant. -/
theorem assoc_memory_from_source {heap : Heap} {next : Nat} {memory : Memory}
    {bounds : ScanBounds} (valid : HeapInvariant heap next) (widths : HeapAtomWidths heap)
    (stored : HeapStored heap next (memoryView memory.data))
    (pages : ScanMemory bounds memory) (layout : cellAddress next ≤ lengthMem memory) :
    AssocMemory heap next memory := by
  have fits := scan_memory_heap_fits pages layout
  refine ⟨stored,?_,?_,?_,?_,heap_fields_encodable valid widths fits⟩
  · intro index p q found
    exact (fields_live valid found).1
  · intro index live
    exact live_pointer_encodable (pointer:=.cell index) live True.intro fits
  · intro index live
    obtain ⟨capacity,maximum⟩ := fits
    change 65536 + 8 * index < 4294967296
    omega
  · intro index live
    change 65536 + 8 * index + 8 ≤ lengthMem memory
    change 65536 + 8 * next ≤ lengthMem memory at layout
    omega

/-- The common EvalMemory is constructed from physical heap/atom contents.
Domain, cell/child encodings, addresses, capacity and atom-child encodings
are derived. The exact atom-record address/load duty remains explicit. -/
theorem eval_memory_from_source {st : AssemblyLisp.EvalState} {memory : Memory}
    {bounds : ScanBounds} (valid : HeapInvariant st.data.heap st.data.next)
    (widths : HeapAtomWidths st.data.heap) (fields : AtomicFieldWidths st)
    (stored : HeapStored st.data.heap st.data.next (memoryView memory.data))
    (records : AtomRecordsStored st memory) (pages : ScanMemory bounds memory)
    (layout : cellAddress st.data.next ≤ lengthMem memory) : EvalMemory st memory := by
  refine ⟨assoc_memory_from_source valid widths stored pages layout, ?_, ?_⟩
  · change 65536 + 8 * st.data.next ≤ lengthMem memory at layout
    omega
  · intro symbol p q found
    obtain ⟨room,first,second⟩ := records symbol p q found
    have encoded := fetch_fields_encodable valid widths fields (scan_memory_heap_fits pages layout)
      (pointer:=.atom symbol) found
    exact ⟨room,encoded.1,encoded.2,first,second⟩

/-- Initialized READ and all18 existing named Eval branches derive the source
parts of the final common memory representation. Exact physical heap/record
contents, layout and scanner memory remain explicit invariants; this theorem
does not derive those contents from an interpreter execution. -/
theorem record_parsed_eval_memory (world : X86.BiosWorld)
    {metadata : PrimitiveSourceMetadata} {parsed : AssemblyReader.ReaderState}
    {expression result : Ptr} {out : AssemblyLisp.EvalState}
    {readEvents evalEvents : List X86.BiosEvent} {cost : Nat} {after : SourceNames}
    {bounds : ScanBounds} {memory : Memory}
    (read : AssemblyReader.ReadFields browserReaderContext (InitialSource.reader world) parsed expression readEvents)
    (eval : RecordNamedEvalCost metadata parsed.eval expression (.atom 0) out result evalEvents cost
      (SourceNames.ofReader parsed) after) (atoms : after.finish ≤ 32768)
    (stored : HeapStored out.data.heap out.data.next (memoryView memory.data))
    (records : AtomRecordsStored out memory) (pages : ScanMemory bounds memory)
    (layout : cellAddress out.data.next ≤ lengthMem memory) :
    EvalMemory out memory ∧ Encodable result := by
  obtain ⟨valid,live,widths,represented⟩ := record_parsed_source_invariants world read eval atoms
  exact ⟨eval_memory_from_source valid widths.heap widths.fields stored records pages layout,
    live_pointer_encodable live widths.result (scan_memory_heap_fits pages layout)⟩

end SectorLisp.WasmBridge.RepairedReader.SourceHeap
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.assoc_memory_from_source
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.eval_memory_from_source
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.record_parsed_eval_memory
