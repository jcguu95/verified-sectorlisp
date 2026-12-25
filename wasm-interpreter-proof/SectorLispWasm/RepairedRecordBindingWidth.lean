import SectorLispWasm.RepairedGcAtomWidth
import SectorLispWasm.RepairedRecordNamedSourceProperties

namespace SectorLisp.WasmBridge.RepairedReader.SourceHeap

theorem atom_width_of_print_fits {p : Ptr} (fits : PrintResultFits p) : AtomWidth p := by
  cases p with
  | atom symbol => exact fits
  | cell index => trivial

theorem fetch_atom_widths {st : AssemblyLisp.EvalState} {pointer p q : Ptr}
    (heap : HeapAtomWidths st.data.heap) (fields : AtomicFieldWidths st)
    (found : AssemblyLisp.fetch st pointer=some (p,q)) : AtomWidth p ∧ AtomWidth q := by
  cases pointer with
  | atom symbol =>
    have children:=(fields symbol p q found).2
    exact ⟨atom_width_of_print_fits children.1,atom_width_of_print_fits children.2⟩
  | cell index => exact heap index p q found

theorem binding_fetch_atom_widths {heap : Heap} {pointer p q : Ptr}
    (widths : HeapAtomWidths heap) (found : Lisp.fetch heap pointer=some (p,q)) :
    AtomWidth p ∧ AtomWidth q := by
  cases pointer with
  | atom symbol => cases found
  | cell index => exact widths index p q found

theorem assoc_atom_width {heap : Heap} {key environment result : Ptr}
    (source : AssemblyLisp.Assoc heap key environment result) (widths : HeapAtomWidths heap) :
    AtomWidth result := by
  induction source with
  | hit environmentCell bindingCell => exact (binding_fetch_atom_widths widths bindingCell).2
  | miss environmentCell bindingCell different tail ih => exact ih

/-- Both Pairlis allocations derive child atom widths from the real source
fetches and the current environment; no post-binding width is presumed. -/
theorem pairlis_atom_widths {st out : Lisp.State} {parameters arguments environment result : Ptr}
    (source : AssemblyLisp.Pairlis st parameters arguments environment out result)
    (widths : HeapAtomWidths st.heap) (environmentWidth : AtomWidth environment) :
    HeapAtomWidths out.heap ∧ AtomWidth result := by
  induction source with
  | nil => exact ⟨widths,environmentWidth⟩
  | @binding st out parameters arguments environment p ps q qs result first second child ih =>
    have pWidth:=(binding_fetch_atom_widths widths first).1
    have qWidth:=(binding_fetch_atom_widths widths second).1
    exact ih (heap_atom_widths_write (heap_atom_widths_write widths pWidth qWidth)
      True.intro environmentWidth) True.intro

abbrev NameOffsetsBelow (names : SourceNames) : Prop := RecordOffsetsBelow names.records names.finish

/-- The existing named READ witness supplies the exact current table. Every
result width is derived from its finite parser and concrete refreshed bytes. -/
theorem record_named_read_atom_widths {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {arguments first environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat} {before after : SourceNames}
    (source : RecordNamedReadCost metadata st arguments first environment out result events cost before after)
    (names : NameOffsetsBelow before) (widths : HeapAtomWidths st.data.heap) (limit : after.finish≤32768) :
    NameOffsetsBelow after ∧ HeapAtomWidths out.data.heap ∧ AtomWidth result ∧ AtomicFieldWidths out := by
  obtain ⟨reader,final,boundary,initial,finalEq,old,new,read⟩:=source
  have readerNames : RecordOffsetsBelow (readRawState reader).records (readRawState reader).finish := by
    simpa only [←old,SourceNames.ofReader,readRawState] using names
  have readerWidths : HeapAtomWidths (readRawState reader).eval.data.heap := by
    simpa only [readRawState,initial] using widths
  have finalLimit : final.finish≤32768 := by simpa only [←new,SourceNames.ofReader] using limit
  obtain ⟨offsets,heap,result,fields⟩:=read_fields_atom_widths browserReaderContext
    (read_fields_cost_erases read) readerNames readerWidths finalLimit
  refine ⟨?_,?_,result,?_⟩
  · simpa only [←new,SourceNames.ofReader] using offsets
  · simpa only [finalEq] using heap
  · simpa only [finalEq] using fields

/-- PRINT retains heap and atomic fields. Its existing raw-result source guard
derives the returned atom width, without replacing the result by NIL. -/
theorem record_named_print_atom_widths {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {arguments first environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat} {before after : SourceNames}
    (source : RecordNamedPrintCost metadata st arguments first environment out result events cost before after)
    (names : NameOffsetsBelow before) (widths : HeapAtomWidths st.data.heap) (fields : AtomicFieldWidths st) :
    NameOffsetsBelow after ∧ HeapAtomWidths out.data.heap ∧ AtomWidth result ∧ AtomicFieldWidths out := by
  obtain ⟨same,metadata,print⟩:=source
  have original:=print_builtin_cost_erases browserPrintContext before.spelling print
  obtain ⟨dataEq,fieldsEq,cacheEq,keysEq⟩:=AssemblyPrinter.print_builtin_frame original
  obtain ⟨registers,requests,execution,returned,bounded,output,eventEq⟩:=original
  refine ⟨by rw [same];exact names,by rw [dataEq];exact widths,?_,?_⟩
  · cases result with
    | atom symbol => exact bounded
    | cell index => trivial
  · intro symbol p q found
    rw [fieldsEq] at found
    exact fields symbol p q found

end SectorLisp.WasmBridge.RepairedReader.SourceHeap
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.fetch_atom_widths
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.assoc_atom_width
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.pairlis_atom_widths
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.record_named_read_atom_widths
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.record_named_print_atom_widths
