import SectorLispWasm.RepairedRecordBindingWidth
import SectorLispWasm.RepairedRawNamedSourceProperties

namespace SectorLisp.WasmBridge.RepairedReader.SourceHeap

/-- Original finite READ derives names, heap/result atom widths and every raw
    field width from unsigned halfwords. No cell liveness or machine run is assumed. -/
theorem read_raw_fields_atom_widths (context : AssemblyReader.ReaderContext)
    {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent}
    (source : ReadRawFields context st out value events)
    (records : RecordOffsetsBelow st.records st.finish) (heap : HeapAtomWidths st.eval.data.heap)
    (limit : out.finish≤32768) :
    RecordOffsetsBelow out.records out.finish ∧ HeapAtomWidths out.eval.data.heap ∧
    AtomWidth value ∧ AtomicFieldWidths out.eval := by
  obtain ⟨parsed,read,rfl⟩:=source
  obtain ⟨names,widths,result⟩:=(read_atom_widths context read).2 records heap limit
  exact ⟨names,widths,result,raw_fields_widths (recordByte parsed.records) parsed.eval⟩

/-- Exact raw named READ carries the actual reader name boundary; widths follow
    from finite parsing and the final atom ceiling, without an atom-only field map. -/
theorem raw_record_named_read_atom_widths {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {arguments first environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat} {before after : SourceNames}
    (source : RawRecordNamedReadCost metadata st arguments first environment out result events cost before after)
    (names : NameOffsetsBelow before) (widths : HeapAtomWidths st.data.heap) (limit : after.finish≤32768) :
    NameOffsetsBelow after ∧ HeapAtomWidths out.data.heap ∧ AtomWidth result ∧ AtomicFieldWidths out := by
  obtain ⟨reader,final,boundary,initial,finalEq,old,new,read⟩:=source
  have readerNames : RecordOffsetsBelow (readRawState reader).records (readRawState reader).finish := by
    simpa only [←old,SourceNames.ofReader,readRawState] using names
  have readerWidths : HeapAtomWidths (readRawState reader).eval.data.heap := by
    simpa only [readRawState,initial] using widths
  have finalLimit : final.finish≤32768 := by simpa only [←new,SourceNames.ofReader] using limit
  obtain ⟨offsets,heap,result,fields⟩:=read_raw_fields_atom_widths browserReaderContext
    (read_raw_fields_cost_erases read) readerNames readerWidths finalLimit
  refine ⟨?_,?_,result,?_⟩
  · simpa only [←new,SourceNames.ofReader] using offsets
  · simpa only [finalEq] using heap
  · simpa only [finalEq] using fields

/-- Original PRINT retains the source heap/fields and derives returned atom
    width; this theorem does not equate arbitrary large-cell encoding aliases. -/
theorem raw_record_named_print_atom_widths {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {arguments first environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat} {before after : SourceNames}
    (source : RawRecordNamedPrintCost metadata st arguments first environment out result events cost before after)
    (names : NameOffsetsBelow before) (widths : HeapAtomWidths st.data.heap) (fields : AtomicFieldWidths st) :
    NameOffsetsBelow after ∧ HeapAtomWidths out.data.heap ∧ AtomWidth result ∧ AtomicFieldWidths out := by
  exact record_named_print_atom_widths source names widths fields

end SectorLisp.WasmBridge.RepairedReader.SourceHeap
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.read_raw_fields_atom_widths
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.raw_record_named_read_atom_widths
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.raw_record_named_print_atom_widths
