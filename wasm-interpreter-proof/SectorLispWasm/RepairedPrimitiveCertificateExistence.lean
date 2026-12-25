import SectorLispWasm.RepairedCertifiedHeapInvariant

namespace SectorLisp.WasmBridge.RepairedReader.SourceHeap

/-- Concrete finite READ constructs its exact named cost annotation. The actual
reader and before/after names are retained; no annotated READ is an input.
The existing metadata boundary remains explicit, not replaced by True. -/
theorem named_read_exists (metadata : PrimitiveSourceMetadata)
    {reader final : AssemblyReader.ReaderState} {result arguments first environment : Ptr}
    {events : List X86.BiosEvent}
    (boundary : metadata.readerBoundary reader.eval reader)
    (source : AssemblyReader.Read browserReaderContext (readRawState reader) final result events) :
    ∃ cost,NamedReadCost metadata reader.eval arguments first environment final.eval
      result events cost (.ofReader reader) (.ofReader final) := by
  obtain ⟨cost,annotated⟩:=read_cost_exists browserReaderContext source
  exact ⟨cost,reader,final,boundary,rfl,rfl,rfl,rfl,annotated⟩

/-- Concrete finite typed PRINT constructs its exact named cost annotation and
keeps the same name boundary and raw result. No forced NIL result or future
machine execution is assumed. -/
theorem named_print_exists (metadata : PrimitiveSourceMetadata)
    {st out : AssemblyLisp.EvalState} {names : SourceNames}
    {result arguments first environment : Ptr} {events : List X86.BiosEvent}
    (spelling : metadata.printerNames st names.spelling)
    (source : AssemblyPrinter.PrintBuiltin browserPrintContext names.spelling
      st arguments first environment out result events) :
    ∃ cost,NamedPrintCost metadata st arguments first environment out result events cost names names := by
  obtain ⟨cost,annotated⟩:=print_builtin_cost_exists browserPrintContext names.spelling source
  exact ⟨cost,rfl,spelling,annotated⟩

/-- Original READ supplies its primitive Apply certificate directly. Only
metadata, the actual argument load and scalar final heap/name capacities remain
explicit; neither a named cost nor a certified child is supplied. -/
theorem read_certificate_exists (metadata : PrimitiveSourceMetadata) (ceiling : EvaluationCeiling)
    {reader final : AssemblyReader.ReaderState} {result arguments first tail environment : Ptr}
    {symbol : Nat} {events : List X86.BiosEvent}
    (kind : AssemblyLisp.builtinKind symbol=.read)
    (fields : AssemblyLisp.fetch reader.eval arguments=some (first,tail))
    (boundary : metadata.readerBoundary reader.eval reader)
    (source : AssemblyReader.Read browserReaderContext (readRawState reader) final result events)
    (heap : final.eval.data.next≤ceiling.heap) (atoms : final.finish≤ceiling.atoms) :
    ∃ cost,CertifiedApplyCost metadata ceiling reader.eval (.atom symbol) arguments environment
      final.eval result events (1+cost) (.ofReader reader) (.ofReader final) := by
  obtain ⟨cost,annotated⟩:=named_read_exists metadata boundary source
  exact ⟨cost,.read kind fields annotated ⟨heap,atoms⟩⟩

/-- Original typed PRINT supplies its primitive Apply certificate directly.
Its post-heap capacity follows from the exact source frame, so only initial
heap capacity, the existing PRINT frontier bound and name capacity are needed. -/
theorem print_certificate_exists (metadata : PrimitiveSourceMetadata) (ceiling : EvaluationCeiling)
    {st out : AssemblyLisp.EvalState} {names : SourceNames}
    {result arguments first tail environment : Ptr} {symbol : Nat} {events : List X86.BiosEvent}
    (kind : AssemblyLisp.builtinKind symbol=.print)
    (fields : AssemblyLisp.fetch st arguments=some (first,tail))
    (spelling : metadata.printerNames st names.spelling)
    (source : AssemblyPrinter.PrintBuiltin browserPrintContext names.spelling
      st arguments first environment out result events)
    (frontier : st.data.next≤8192) (heap : st.data.next≤ceiling.heap)
    (atoms : names.finish≤ceiling.atoms) :
    ∃ cost,CertifiedApplyCost metadata ceiling st (.atom symbol) arguments environment
      out result events (1+cost) names names := by
  obtain ⟨cost,annotated⟩:=named_print_exists metadata spelling source
  have dataEq:=(AssemblyPrinter.print_builtin_frame source).1
  refine ⟨cost,.print kind fields annotated frontier ⟨?_,atoms⟩⟩
  rw [dataEq]
  exact heap

end SectorLisp.WasmBridge.RepairedReader.SourceHeap
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.named_read_exists
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.named_print_exists
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.read_certificate_exists
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.print_certificate_exists
