import SectorLispWasm.RepairedReadHeapInvariant
import SectorLispWasm.RepairedCopyExistence

namespace SectorLisp.WasmBridge.RepairedReader.SourceHeap

/-- The successful original outer READ itself supplies heap order, freshness and
finite root representation. Only mark and copied-tree space are left as scalar
source resource duties for canonical collection. No post-READ shape or GC result
is an input. This theorem concerns source collection, not a new browser call. -/
theorem parsed_gc_exists (world : X86.BiosWorld)
    {parsed : AssemblyReader.ReaderState} {root : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyReader.Read browserReaderContext (InitialSource.reader world) parsed root events) :
    HeapInvariant parsed.eval.data.heap parsed.eval.data.next ∧
    OldPtr parsed.eval.data.next root ∧ ∃ v,Represents parsed.eval.data.heap root v ∧
      ∀ (mark : Nat) (ceiling : EvaluationCeiling), mark≤parsed.eval.data.next →
        parsed.eval.data.next+v.cells≤ceiling.heap →
        ∃ out next copied cost,
          SourceGcCompatibility ceiling mark parsed.eval root out next copied ∧
          HeapCollectCost mark parsed.eval.data.heap parsed.eval.data.next root out next copied cost ∧
          C.HeapCollect mark parsed.eval.data.heap parsed.eval.data.next root out next copied ∧
          mark≤next ∧ next≤mark+v.cells ∧ cost=1+3*(next-mark) ∧ cost≤1+3*v.cells := by
  obtain ⟨valid,live,v,represented⟩:=initialized_read world source
  refine ⟨valid,live,v,represented,?_⟩
  intro mark ceiling order space
  exact CanonicalGc.source_exists represented valid.fresh valid.ordered mark order ceiling space

/-- Source-cost annotations do not add a shape assumption: erasing the finite
cost derivation gives the original READ used above. All original READ branches,
including recursive head/tail allocations, are covered. -/
theorem costed_parsed_heap (world : X86.BiosWorld)
    {parsed : AssemblyReader.ReaderState} {root : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    (source : ReadCost browserReaderContext (InitialSource.reader world) parsed root events cost) :
    HeapInvariant parsed.eval.data.heap parsed.eval.data.next ∧ OldPtr parsed.eval.data.next root ∧
    ∃ v,Represents parsed.eval.data.heap root v :=
  initialized_read world (read_cost_erases browserReaderContext source)

end SectorLisp.WasmBridge.RepairedReader.SourceHeap

#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.parsed_gc_exists
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.costed_parsed_heap
