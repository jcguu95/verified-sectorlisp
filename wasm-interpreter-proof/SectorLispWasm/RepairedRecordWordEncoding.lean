import SectorLispWasm.RepairedRecordMixedParsedInvariant
import SectorLispWasm.ScanMemory

namespace SectorLisp.WasmBridge.RepairedReader.SourceHeap
open SlispCompiler.Wasm

/-- The actual eight-byte heap layout fits within a WebAssembly32 memory.
This permits heaps larger than the original sixteen-bit PRINT window. -/
def HeapMemoryFits (next memoryBytes : Nat) : Prop :=
  65536 + 8 * next ≤ memoryBytes ∧ memoryBytes ≤ 4294967296

/-- The existing scanner memory invariant supplies the WebAssembly32 size
bound. Only the actual heap's inclusion in that memory remains a layout duty. -/
theorem scan_memory_heap_fits {bounds : ScanBounds} {memory : Wasm.Memory} {next : Nat}
    (pages : ScanMemory bounds memory) (layout : cellAddress next ≤ Wasm.lengthMem memory) :
    HeapMemoryFits next (Wasm.lengthMem memory) := by
  obtain ⟨old,whole,limit⟩ := pages.pages
  have maximum := bounds.pagesFit
  constructor
  · exact layout
  · rw [whole]
    change old * 65536 ≤ 4294967296
    omega

/-- Atom width and cell liveness derive word encoding from the physical memory
bound; the encoded result is not an additional premise. -/
theorem live_pointer_encodable {next memoryBytes : Nat} {pointer : Ptr}
    (live : OldPtr next pointer) (width : AtomWidth pointer)
    (memory : HeapMemoryFits next memoryBytes) : Encodable pointer := by
  cases pointer with
  | atom symbol => exact width
  | cell index =>
    change index < next at live
    change 32768 + 4 * index < 4294967296
    obtain ⟨fits,maximum⟩ := memory
    omega

/-- Every allocated heap field has an exact word representation. This uses
allocation history rather than assuming that all stored pointers encode. -/
theorem heap_fields_encodable {heap : Heap} {next memoryBytes : Nat}
    (valid : HeapInvariant heap next) (widths : HeapAtomWidths heap)
    (memory : HeapMemoryFits next memoryBytes) :
    ∀ index p q, heap index = some (p,q) → Encodable p ∧ Encodable q := by
  intro index p q found
  have live := fields_live valid found
  have width := widths index p q found
  exact ⟨live_pointer_encodable live.2.1 width.1 memory,
    live_pointer_encodable live.2.2 width.2 memory⟩

/-- Both atom-record fetches and heap fetches return encodable words. The raw
invalid-record behavior is outside this existing typed source fetch relation. -/
theorem fetch_fields_encodable {st : AssemblyLisp.EvalState} {memoryBytes : Nat}
    {pointer p q : Ptr} (valid : HeapInvariant st.data.heap st.data.next)
    (widths : HeapAtomWidths st.data.heap) (fields : AtomicFieldWidths st)
    (memory : HeapMemoryFits st.data.next memoryBytes)
    (found : AssemblyLisp.fetch st pointer = some (p,q)) : Encodable p ∧ Encodable q := by
  cases pointer with
  | atom symbol =>
    have narrow := (fields symbol p q found).2
    constructor
    · cases p <;> simp only [PrintResultFits,Encodable] at * <;> omega
    · cases q <;> simp only [PrintResultFits,Encodable] at * <;> omega
  | cell index => exact heap_fields_encodable valid widths memory index p q found

/-- Initialized READ and every existing named Eval constructor derive the
result and whole final heap's word encodings, including either original GC
order. The exact named source run, finite atom space and physical memory
capacity remain explicit. No source certificate or machine run is assumed. -/
theorem record_parsed_word_encodings (world : X86.BiosWorld)
    {metadata : PrimitiveSourceMetadata} {parsed : AssemblyReader.ReaderState}
    {expression result : Ptr} {out : AssemblyLisp.EvalState}
    {readEvents evalEvents : List X86.BiosEvent} {cost memoryBytes : Nat} {after : SourceNames}
    (read : AssemblyReader.ReadFields browserReaderContext (InitialSource.reader world) parsed expression readEvents)
    (eval : RecordNamedEvalCost metadata parsed.eval expression (.atom 0) out result evalEvents cost
      (SourceNames.ofReader parsed) after) (atoms : after.finish ≤ 32768)
    (memory : HeapMemoryFits out.data.next memoryBytes) :
    Encodable result ∧
      (∀ index p q, out.data.heap index = some (p,q) → Encodable p ∧ Encodable q) ∧
      (∀ pointer p q, AssemblyLisp.fetch out pointer = some (p,q) → Encodable p ∧ Encodable q) := by
  obtain ⟨valid,live,widths,represented⟩ := record_parsed_source_invariants world read eval atoms
  exact ⟨live_pointer_encodable live widths.result memory,
    heap_fields_encodable valid widths.heap memory,
    fun _ _ _ found => fetch_fields_encodable valid widths.heap widths.fields memory found⟩

/-- The exact final result word decodes to the source pointer, with no wrap.
Its encoding and the memory-size bound are derived, not assumptions. This
does not assert a machine run or erase the source metadata/resource duties. -/
theorem record_parsed_result_word (world : X86.BiosWorld)
    {metadata : PrimitiveSourceMetadata} {parsed : AssemblyReader.ReaderState}
    {expression result : Ptr} {out : AssemblyLisp.EvalState}
    {readEvents evalEvents : List X86.BiosEvent} {cost : Nat} {after : SourceNames}
    {bounds : ScanBounds} {memory : Wasm.Memory}
    (read : AssemblyReader.ReadFields browserReaderContext (InitialSource.reader world) parsed expression readEvents)
    (eval : RecordNamedEvalCost metadata parsed.eval expression (.atom 0) out result evalEvents cost
      (SourceNames.ofReader parsed) after) (atoms : after.finish ≤ 32768)
    (pages : ScanMemory bounds memory) (layout : cellAddress out.data.next ≤ Wasm.lengthMem memory) :
    (runtimeWord result).toNat = SlispCompiler.pointerWord result ∧
      decodePointer (runtimeWord result).toNat = some result := by
  have encoded := (record_parsed_word_encodings world read eval atoms
    (scan_memory_heap_fits pages layout)).1
  exact ⟨runtimeWord_toNat encoded,decode_runtimeWord encoded⟩

end SectorLisp.WasmBridge.RepairedReader.SourceHeap
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.scan_memory_heap_fits
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.live_pointer_encodable
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.heap_fields_encodable
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.fetch_fields_encodable
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.record_parsed_word_encodings
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.record_parsed_result_word
