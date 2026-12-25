import SectorLispWasm.RepairedRecordHeapGrowth
import SectorLispWasm.RepairedRecordCertifiedSourceCost

namespace SectorLisp.WasmBridge

/-- A finite corrected READ constructs its exact named source cost. Only the
existing SOURCE metadata boundary is supplied; no cost annotation or machine
execution is a premise. -/
theorem record_named_read_cost_from_fields {metadata : PrimitiveSourceMetadata}
    {reader final : AssemblyReader.ReaderState} {arguments first environment value : Ptr}
    {events : List X86.BiosEvent}
    (source : AssemblyReader.ReadFields browserReaderContext (readRawState reader) final value events)
    (boundary : metadata.readerBoundary reader.eval reader) :
    ∃ cost, RecordNamedReadCost metadata reader.eval arguments first environment final.eval value events cost
      (SourceNames.ofReader reader) (SourceNames.ofReader final) := by
  obtain ⟨cost,read⟩ := read_fields_cost_exists source
  exact ⟨cost,reader,final,boundary,rfl,rfl,rfl,rfl,read⟩

/-- Source READ ticks derive final heap resources; the finite final atom
bound supplies the name resource. No post-READ heap bound or machine run is
assumed. This constructs the existing all18 READ certificate branch. -/
theorem record_apply_read_certificate {metadata : PrimitiveSourceMetadata} {ceiling : EvaluationCeiling}
    {st out : AssemblyLisp.EvalState} {arguments first rest environment value : Ptr}
    {events : List X86.BiosEvent} {cost symbol : Nat} {before after : SourceNames}
    (source : RecordNamedReadCost metadata st arguments first environment out value events cost before after)
    (kind : AssemblyLisp.builtinKind symbol = .read)
    (found : AssemblyLisp.fetch st arguments = some (first,rest))
    (budget : st.data.next + cost ≤ ceiling.heap) (atoms : after.finish ≤ ceiling.atoms) :
    RecordCertifiedApplyCost metadata ceiling st (.atom symbol) arguments environment out value events
      (1+cost) before after := by
  have growth := record_named_read_heap_growth source
  exact .read kind found source ⟨by omega,atoms⟩

/-- Starting from the actual finite corrected READ relation, derive its cost,
named source annotation and complete READ certificate branch. The source
metadata boundary, dispatch/fetch and finite resource duties remain explicit;
full every-node annotation/certificate and machine correctness stay open. -/
theorem finite_read_source_certificate {metadata : PrimitiveSourceMetadata}
    {reader final : AssemblyReader.ReaderState} {arguments first rest environment value : Ptr}
    {events : List X86.BiosEvent} {symbol : Nat}
    (source : AssemblyReader.ReadFields browserReaderContext (readRawState reader) final value events)
    (boundary : metadata.readerBoundary reader.eval reader)
    (kind : AssemblyLisp.builtinKind symbol = .read)
    (found : AssemblyLisp.fetch reader.eval arguments = some (first,rest)) :
    ∃ cost, RecordNamedReadCost metadata reader.eval arguments first environment final.eval value events cost
      (SourceNames.ofReader reader) (SourceNames.ofReader final) ∧
      ∀ ceiling : EvaluationCeiling, reader.eval.data.next + cost ≤ ceiling.heap →
        final.finish ≤ ceiling.atoms →
        RecordCertifiedApplyCost metadata ceiling reader.eval (.atom symbol) arguments environment
          final.eval value events (1+cost) (SourceNames.ofReader reader) (SourceNames.ofReader final) := by
  obtain ⟨cost,named⟩ := record_named_read_cost_from_fields (arguments:=arguments) (first:=first)
    (environment:=environment) source boundary
  exact ⟨cost,named,fun _ budget atoms => record_apply_read_certificate named kind found budget atoms⟩

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.record_named_read_cost_from_fields
#print axioms SectorLisp.WasmBridge.record_apply_read_certificate
#print axioms SectorLisp.WasmBridge.finite_read_source_certificate
