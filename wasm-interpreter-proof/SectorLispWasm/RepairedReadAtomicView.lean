import SectorLispWasm.InternAtomicView
import SectorLispWasm.RepairedReadHeapMemory

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

/-- Source bytes determined by the complete original ordered name records.
The terminating NUL and the as-yet-unallocated suffix are zero. -/
def recordByte : List (Nat × List X86.Byte) → Nat → X86.Byte
  | [], _ => 0
  | (offset,name)::rest, address =>
    if offset≤address ∧ address≤offset+name.length then
      name[address-offset]?.getD 0
    else recordByte rest address

/-- Contiguous original name representation determines every byte before the
current frontier, including all intervening NULs. -/
theorem InternDynamicStored.byte_view {m : Memory} {offset finish : Nat}
    {records : List (Nat × List X86.Byte)}
    (stored : InternDynamicStored m offset finish records) :
    ∀ address, offset≤address → address<finish →
      memoryView m.data address=recordByte records address := by
  induction stored with
  | nil offset => intro address lower upper; omega
  | cons offset finish name records spelling nonzero atom tail ih =>
    intro address lower upper
    by_cases inside : address≤offset+name.length
    · by_cases letter : address<offset+name.length
      · have bound : address-offset<name.length := by omega
        have found : name[address-offset]?=some name[address-offset] :=
          List.getElem?_eq_getElem bound
        have actual := spelling.bytes (address-offset) name[address-offset] found
        have same : offset+(address-offset)=address := by omega
        rw [same] at actual
        simpa [recordByte,lower,inside,found] using actual
      · have same : address=offset+name.length := by omega
        subst address
        have index : offset+name.length-offset=name.length := by omega
        simpa [recordByte,index] using spelling.nul
    · simpa only [recordByte,show ¬(offset≤address ∧ address≤offset+name.length) by omega,
        ite_false] using ih address (by omega) upper

/-- The record-defined source view is zero after its current contiguous frontier. -/
theorem InternDynamicStored.byte_above {m : Memory} {offset finish : Nat}
    {records : List (Nat × List X86.Byte)}
    (stored : InternDynamicStored m offset finish records) :
    ∀ address, finish≤address → recordByte records address=0 := by
  induction stored with
  | nil => intro address lower; rfl
  | cons offset finish name records spelling nonzero atom tail ih =>
    intro address lower
    have next := tail.lower
    simp only [recordByte,show ¬(offset≤address ∧ address≤offset+name.length) by omega,
      ite_false]
    exact ih address lower

namespace RepairedReader

/-- The complete existing READ memory invariant now determines every atom-region
byte from source records, including short-name fields beyond the final NUL. -/
theorem ReadMemory.atom_bytes {env : ReadRuntime} {heap : Heap} {count finish : Nat}
    {dynamic : List (Nat × List X86.Byte)} {m : Memory}
    (memory : ReadMemory env heap count finish dynamic m) :
    ∀ address, address<32768 → memoryView m.data address=
      recordByte (InitialBuiltins.originalRecords++dynamic) address := by
  intro address below
  by_cases allocated : address<finish
  · exact memory.dynamicNames.byte_view address (by omega) allocated
  · rw [memory.atomTail address (by omega) below,
      memory.dynamicNames.byte_above address (by omega)]

theorem ReaderMemory.atom_bytes {env : ReadRuntime} {st : AssemblyReader.ReaderState}
    {dynamic : List (Nat × List X86.Byte)} {m : Memory}
    (memory : ReaderMemory env st dynamic m) :
    ∀ address, address<32768 → memoryView m.data address=recordByte st.records address := by
  rw [memory.records]
  exact memory.memory.atom_bytes

/-- The original ordered READ records derive both native field loads and the
full evaluator memory representation. The refreshed map is explicit: the old
frozen-map source transition is not silently asserted to have changed. -/
theorem ReaderMemory.eval_memory_from_records {env : ReadRuntime}
    {st : AssemblyReader.ReaderState} {dynamic : List (Nat × List X86.Byte)} {m : Memory}
    (memory : ReaderMemory env st dynamic m)
    (heap : AssocMemory st.eval.data.heap st.eval.data.next m) :
    EvalMemory {st.eval with atomicFields:=viewAtomicFields (recordByte st.records)} m := by
  refine ⟨heap,memory.memory.atomMemory,?_⟩
  intro symbol p q found
  obtain ⟨room,head,tail,rfl,rfl⟩ :=
    (view_atomic_fields_iff (recordByte st.records) symbol p q).mp found
  refine ⟨room,head,tail,?_,?_⟩
  · simp only [halfAt,memory.atom_bytes symbol (by omega),
      memory.atom_bytes (symbol+1) (by omega),sourceHalf,runtimeWord,
      SlispCompiler.pointerWord,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  · simp only [halfAt,memory.atom_bytes (symbol+2) (by omega),
      memory.atom_bytes (symbol+2+1) (by omega),sourceHalf,runtimeWord,
      SlispCompiler.pointerWord,BitVec.ofNat_toNat,BitVec.setWidth_eq]

/-- Complete actual native31 execution supplies a record-derived field view
for the evaluator, including newly interned atoms. All existing READ branches,
source events, runtime globals and finite resource duties are retained.
The original READ relation still uses its old map; this theorem explicitly
records the refresh needed at the evaluator boundary. -/
theorem evaluator_read_record_memory_correct (env : EvaluatorRuntime)
    (bounds : ScanBounds) (b : HostBindings)
    {st out : AssemblyReader.ReaderState} {value : Ptr}
    {events : List X86.BiosEvent} {cost : Nat}
    (source : ReadCost browserReaderContext (readRawState st) out value events cost)
    (s : StoreRecord) (caller : Frame) (m : Memory) (w : HostWorld)
    (fuel : Nat) (steps hits : I32) (dynamic : List (Nat × List X86.Byte))
    (state : EvaluatorState env st.eval.data.next fuel st.finish steps
      (BitVec.ofNat 32 st.eval.cache.toNat) (extendedByte st.pending)
      (BitVec.ofNat 32 bounds.scratch) hits s m)
    (memory : EvalMemory st.eval m)
    (inputs : ReaderInputs env.toReadRuntime bounds st out cost s caller m w fuel steps dynamic) :
    ∃ actions s' m' w' dynamic' consumed,
      BrowserRun b actions ⟨s,caller,[.basic (.call 31)],w⟩
        ⟨s',caller,[const32 (runtimeWord value)],w'⟩ ∧
      EvaluatorState env out.eval.data.next (fuel-cost) out.finish
        (steps+BitVec.ofNat 32 cost) (BitVec.ofNat 32 out.eval.cache.toNat)
        (extendedByte out.pending) (BitVec.ofNat 32 bounds.scratch) hits s' m' ∧
      EvalMemory {out.eval with atomicFields:=viewAtomicFields (recordByte out.records)} m' ∧
      Encodable value ∧ ReaderMemory env.toReadRuntime out dynamic' m' ∧
      ScanMemory bounds m' ∧ lengthMem m≤lengthMem m' ∧
      ReadSourceEffects browserReaderContext (readRawState st) out events consumed ∧
      ScanEffects w w' ((readRawState st).eval.world.keys.take consumed) ∧
      ScanInput w' out.eval.world.keys ∧ ReaderStoreFrame s s' ∧
      ScanPreserves m m' st.finish := by
  obtain ⟨actions,s',m',w',dynamic',consumed,run,result,heap,encoded,atomic,names,
    pages,growth,sourceEffects,effects,input',frame,bytesFrame⟩ :=
    evaluator_read_heap_correct env bounds b source s caller m w fuel steps hits dynamic
      state memory inputs
  exact ⟨actions,s',m',w',dynamic',consumed,run,result,
    names.eval_memory_from_records heap,encoded,names,pages,growth,sourceEffects,
    effects,input',frame,bytesFrame⟩
end RepairedReader
end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.InternDynamicStored.byte_view
#print axioms SectorLisp.WasmBridge.InternDynamicStored.byte_above
#print axioms SectorLisp.WasmBridge.RepairedReader.ReadMemory.atom_bytes
#print axioms SectorLisp.WasmBridge.RepairedReader.ReaderMemory.atom_bytes
#print axioms SectorLisp.WasmBridge.RepairedReader.ReaderMemory.eval_memory_from_records
#print axioms SectorLisp.WasmBridge.RepairedReader.evaluator_read_record_memory_correct
