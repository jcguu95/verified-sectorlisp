import SectorLispWasm.RepairedRecordHeapGrowth
import SectorLispWasm.CertifiedSourceCost
import SectorLisp.EvalHeap

namespace SectorLisp.WasmBridge

/-- Construct the application GC certificate from actual SOURCE collection,
allocation history, result liveness and its tick budget. Finite result-tree
representation and temporary copy-space are derived. The collection's exact
car-first identity is explicit: arbitrary mixed-order identities are not
equated. No successful machine collection is a premise. -/
theorem application_gc_certificate_from_source {ceiling : EvaluationCeiling}
    {mark next cost : Nat} {st : AssemblyLisp.EvalState} {result root : Ptr}
    {heap : Heap} {names : SourceNames}
    (valid : HeapInvariant st.data.heap st.data.next) (live : OldPtr st.data.next result)
    (markBound : mark ≤ st.data.next)
    (source : HeapCollectCost mark st.data.heap st.data.next result heap next root cost)
    (carFirst : AssemblyLisp.CarFirstHeapCollect mark st.data.heap st.data.next result heap next root)
    (budget : st.data.next + cost ≤ ceiling.heap) (atoms : names.finish ≤ ceiling.atoms) :
    SourceGcCompatibility ceiling mark st result heap next root ∧
      SourceNodeResources ceiling (AssemblyLisp.collect st heap next) names := by
  obtain ⟨lower,upper,copySpace⟩ := heap_collect_copy_space source
  obtain ⟨value,represented⟩ := heapInvariant_represents valid live
  constructor
  · exact ⟨carFirst,valid.ordered,markBound,⟨value,represented,by omega⟩⟩
  · exact ⟨by change next ≤ ceiling.heap;omega,atoms⟩

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.application_gc_certificate_from_source
