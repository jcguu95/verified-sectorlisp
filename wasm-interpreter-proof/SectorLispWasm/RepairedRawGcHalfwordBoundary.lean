import SectorLispWasm.RepairedRawGcOutsideFetch
import SectorLispWasm.RepairedRawFieldCoherence
import SectorLispWasm.RepairedRawSourceHeapFrame

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm

/-- At every mark, the decoded pointer is old exactly when its actual raw
    word is below the first word of that marked cell region. This is a typed
    equivalence, not a liveness assertion or an assumption that width is oldness. -/
theorem decoded_pointer_old_iff {mark word : Nat} {pointer : Ptr}
    (decoded : decodePointer word=some pointer) :
    OldPtr mark pointer ↔ word<32768+4*mark := by
  obtain ⟨encoded,same⟩:=decoded_word_identity decoded
  cases pointer with
  | atom symbol =>
    change symbol<32768 at encoded
    change symbol=word at same
    constructor
    · intro;omega
    · intro;trivial
  | cell address =>
    change 32768+4*address=word at same
    change address<mark ↔ word<32768+4*mark
    omega

/-- Exact necessary and sufficient oldness duties for both actual decoded raw
    halfwords at arbitrary marks, including the still-open smaller-mark region.
    Original decoder-domain failures and cell-valued fields are retained. -/
theorem raw_fields_old_iff {view : Nat → X86.Byte} {symbol mark : Nat} {p q : Ptr}
    (found : rawFields view symbol=some (p,q)) :
    OldPtr mark p ∧ OldPtr mark q ↔
      (sourceHalf view symbol).toNat<32768+4*mark ∧
      (sourceHalf view (symbol+2)).toNat<32768+4*mark := by
  obtain ⟨_,head,tail⟩:=(raw_fields_iff view symbol p q).mp found
  exact and_congr (decoded_pointer_old_iff head) (decoded_pointer_old_iff tail)

/-- Every decoded atom-region halfword is an atom or a cell below8192.
    When the actual mark is at least8192, all these pointers are old. This
    uses both the unsigned load bound and the mark; width alone is insufficient.
    No allocation, liveness, ASCII-only table or target fetch is assumed. -/
theorem raw_fields_old {view : Nat → X86.Byte} {st : AssemblyLisp.EvalState} {mark : Nat}
    (coherent : st.atomicFields=rawFields view) (large : 8192≤mark) :
    AtomicFieldsOld mark st := by
  intro symbol p q found
  rw [coherent] at found
  obtain ⟨_,head,tail⟩:=(raw_fields_iff view symbol p q).mp found
  have first:=decoded_halfword_width (source_half_width view symbol) head
  have second:=decoded_halfword_width (source_half_width view (symbol+2)) tail
  constructor
  · cases p with
    | atom => trivial
    | cell => change _<mark;omega
  · cases q with
    | atom => trivial
    | cell => change _<mark;omega

/-- The actual common raw runtime supplies field coherence itself. Above the
    halfword cell bound, no additional atomic-field oldness duty is needed. -/
theorem raw_record_state_atomic_old {env : RepairedReader.EvaluatorRuntime} {bounds : ScanBounds}
    {st : AssemblyLisp.EvalState} {names : SourceNames} {fuel mark : Nat}
    {steps pending hits : I32} {s : StoreRecord} {m : Memory}
    {dynamic : List (Nat × List X86.Byte)}
    (state : RawRecordEvaluationState env bounds st names fuel steps pending hits s m dynamic)
    (large : 8192≤mark) : AtomicFieldsOld mark st :=
  raw_fields_old state.fields large

/-- Any selected source fetch from a different collected heap derives its own
    outside-pointer duty from the actual common raw state and large mark.
    Collection changes heap/frontier, retaining the same atomic fields. -/
theorem raw_record_state_selected_outside {env : RepairedReader.EvaluatorRuntime} {bounds : ScanBounds}
    {st : AssemblyLisp.EvalState} {names : SourceNames} {fuel mark next frontier : Nat}
    {steps pending hits : I32} {s : StoreRecord} {m : Memory}
    {dynamic : List (Nat × List X86.Byte)} {heap : Heap} {argument p q : Ptr}
    (state : RawRecordEvaluationState env bounds st names fuel steps pending hits s m dynamic)
    (large : 8192≤mark)
    (found : AssemblyLisp.fetch (AssemblyLisp.collect st heap frontier) argument=some (p,q)) :
    FetchAtomicOutside mark next argument p q :=
  fetch_atomic_old_outside (atomic_fields_old_selected (raw_record_state_atomic_old state large) found)

/-- All18 raw named source Eval preserves the actual large-frontier region and
    derives atomic oldness at its returned frontier from source coherence.
    Arbitrary original PRINT aliases and both mixed-GC orders are retained;
    no machine run, successor-field oracle, metadata stability or liveness is
    assumed. This does not establish older existential metadata annotation. -/
theorem raw_eval_atomic_old {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat} {before after : SourceNames}
    (source : RawRecordNamedEvalCost metadata st expression environment out result events cost before after)
    (coherent : st.atomicFields=rawFields (recordByte before.records))
    (large : 8192≤st.data.next) :
    8192≤out.data.next ∧ AtomicFieldsOld out.data.next out := by
  have fields:=raw_record_named_eval_field_coherence source coherent
  have growth:=(raw_eval_keeps source).1
  have next : 8192≤out.data.next := by omega
  exact ⟨next,raw_fields_old fields next⟩

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.raw_fields_old
#print axioms SectorLisp.WasmBridge.RawGcBoundary.raw_record_state_atomic_old
#print axioms SectorLisp.WasmBridge.RawGcBoundary.raw_record_state_selected_outside
#print axioms SectorLisp.WasmBridge.RawGcBoundary.raw_eval_atomic_old

#print axioms SectorLisp.WasmBridge.RawGcBoundary.decoded_pointer_old_iff
#print axioms SectorLisp.WasmBridge.RawGcBoundary.raw_fields_old_iff
