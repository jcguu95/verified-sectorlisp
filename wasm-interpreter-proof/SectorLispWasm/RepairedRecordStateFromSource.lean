import SectorLispWasm.RepairedRecordMemoryFromSource
import SectorLispWasm.RepairedRecordEvaluationState
import SectorLispWasm.RepairedRecordFieldCoherence

namespace SectorLisp.WasmBridge.RepairedReader.SourceHeap
open Wasm SlispCompiler.Wasm

/-- The existing reader's per-cell capacity and initial atom memory derive
the full heap-frontier layout, including the empty heap. -/
theorem read_memory_heap_layout {env : ReadRuntime} {heap : Heap} {next finish : Nat}
    {dynamic : List (Nat × List X86.Byte)} {memory : Memory}
    (names : RepairedReader.ReadMemory env heap next finish dynamic memory) :
    cellAddress next ≤ lengthMem memory := by
  cases next with
  | zero => exact names.atomMemory
  | succ index =>
    have capacity := names.heapCapacity index (by omega)
    simp only [cellAddress] at capacity ⊢
    omega

/-- Exact ordered name memory determines the physical atom records. All
loads are derived from actual name-region bytes; no atom-memory or encoded
field hypothesis is assumed. -/
theorem read_memory_atom_records {env : ReadRuntime} {st : AssemblyLisp.EvalState}
    {names : SourceNames} {dynamic : List (Nat × List X86.Byte)} {memory : Memory}
    (stored : RepairedReader.ReadMemory env st.data.heap st.data.next names.finish dynamic memory)
    (records : names.records = InitialBuiltins.originalRecords ++ dynamic)
    (fields : st.atomicFields = AssemblyReader.recordAtomicFields names.records) :
    AtomRecordsStored st memory := by
  have bytes : ∀ address, address < 32768 →
      memoryView memory.data address = recordByte names.records address := by
    rw [records]
    exact stored.atom_bytes
  intro symbol p q found
  rw [fields,source_record_fields] at found
  obtain ⟨room,head,tail,rfl,rfl⟩ :=
    (view_atomic_fields_iff (recordByte names.records) symbol p q).mp found
  refine ⟨room,?_,?_⟩
  · simp only [halfAt,bytes symbol (by omega),bytes (symbol+1) (by omega),
      sourceHalf,runtimeWord,SlispCompiler.pointerWord,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  · simp only [halfAt,bytes (symbol+2) (by omega),bytes (symbol+2+1) (by omega),
      sourceHalf,runtimeWord,SlispCompiler.pointerWord,BitVec.ofNat_toNat,BitVec.setWidth_eq]

/-- Construct the complete existing record evaluator state from source heap
invariants, actual runtime/name memory and record coherence. Its EvalMemory,
field encodings and full heap layout are derived. Preservation of these
inputs at every recursive node and full source certificates remain open. -/
theorem record_state_from_source {env : EvaluatorRuntime} {bounds : ScanBounds}
    {st : AssemblyLisp.EvalState} {names : SourceNames} {fuel : Nat}
    {steps pending hits : I32} {store : StoreRecord} {memory : Memory}
    {dynamic : List (Nat × List X86.Byte)}
    (runtime : EvaluatorState env st.data.next fuel names.finish steps
      (BitVec.ofNat 32 st.cache.toNat) pending (BitVec.ofNat 32 bounds.scratch) hits store memory)
    (stored : RepairedReader.ReadMemory env.toReadRuntime st.data.heap st.data.next names.finish dynamic memory)
    (pages : ScanMemory bounds memory) (valid : HeapInvariant st.data.heap st.data.next)
    (widths : HeapAtomWidths st.data.heap)
    (records : names.records = InitialBuiltins.originalRecords ++ dynamic)
    (fields : st.atomicFields = AssemblyReader.recordAtomicFields names.records) :
    RecordEvaluationState env bounds st names fuel steps pending hits store memory dynamic := by
  have fieldWidths : AtomicFieldWidths st := by
    intro symbol p q found
    rw [fields] at found
    unfold AssemblyReader.recordAtomicFields at found
    split at found
    · rename_i bound
      cases found
      exact ⟨by omega,bound.2.1,bound.2.2⟩
    · contradiction
  exact ⟨runtime,eval_memory_from_source valid widths fieldWidths stored.heap
      (read_memory_atom_records stored records fields) pages (read_memory_heap_layout stored),
    stored,pages,records,fields⟩

/-- Initialized READ and all18 existing named Eval constructors derive the
source invariants and final record map used to construct the common evaluator
state. The actual runtime/name-memory representation remains explicit; no
complete EvalMemory or final field-map premise is supplied. -/
theorem record_parsed_record_state (world : X86.BiosWorld)
    {metadata : PrimitiveSourceMetadata} {parsed : AssemblyReader.ReaderState}
    {expression result : Ptr} {out : AssemblyLisp.EvalState}
    {readEvents evalEvents : List X86.BiosEvent} {cost : Nat} {after : SourceNames}
    {env : EvaluatorRuntime} {bounds : ScanBounds} {fuel : Nat}
    {steps pending hits : I32} {store : StoreRecord} {memory : Memory}
    {dynamic : List (Nat × List X86.Byte)}
    (read : AssemblyReader.ReadFields browserReaderContext (InitialSource.reader world) parsed expression readEvents)
    (eval : RecordNamedEvalCost metadata parsed.eval expression (.atom 0) out result evalEvents cost
      (SourceNames.ofReader parsed) after) (atoms : after.finish ≤ 32768)
    (runtime : EvaluatorState env out.data.next fuel after.finish steps
      (BitVec.ofNat 32 out.cache.toNat) pending (BitVec.ofNat 32 bounds.scratch) hits store memory)
    (stored : RepairedReader.ReadMemory env.toReadRuntime out.data.heap out.data.next after.finish dynamic memory)
    (pages : ScanMemory bounds memory)
    (records : after.records = InitialBuiltins.originalRecords ++ dynamic) :
    RecordEvaluationState env bounds out after fuel steps pending hits store memory dynamic := by
  obtain ⟨valid,live,widths,represented⟩ := record_parsed_source_invariants world read eval atoms
  exact record_state_from_source runtime stored pages valid widths.heap records
    (record_parsed_field_coherence world read eval)

end SectorLisp.WasmBridge.RepairedReader.SourceHeap
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.read_memory_heap_layout
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.read_memory_atom_records
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.record_state_from_source
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.record_parsed_record_state
