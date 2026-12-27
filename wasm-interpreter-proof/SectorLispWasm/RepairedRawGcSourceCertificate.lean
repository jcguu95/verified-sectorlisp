import SectorLispWasm.RepairedRawCallBudgets
import SectorLispWasm.RepairedRawCertifiedSourceCost
import SectorLispWasm.RepairedRawCopySourceBounds

namespace SectorLisp.WasmBridge
open RepairedReader

/-- Exact finite source-copy identity and one call budget construct the raw GC
    certificate and endpoint resources. Peak capacity is derived; heap ordering,
    global child liveness and represented trees are unnecessary. -/
theorem raw_gc_certificate_from_source_budget {ceiling : EvaluationCeiling}
    {st : AssemblyLisp.EvalState} {mark sourceFuel next cost : Nat} {pointer root : Ptr}
    {heap : Heap} {names : SourceNames} {result : CopyResult}
    (gc : HeapCollectCost mark st.data.heap st.data.next pointer heap next root cost)
    (source : copy st.data.heap mark sourceFuel st.data.heap st.data.next pointer=some result)
    (heapEq : heap=C.compactHeap result.heap mark st.data.next (result.next-st.data.next))
    (nextEq : next=mark+(result.next-st.data.next))
    (rootEq : root=mapPtr (C.renumber mark st.data.next) result.root)
    (order : mark≤st.data.next) (budget : st.data.next+cost≤ceiling.heap)
    (atoms : names.finish≤ceiling.atoms) :
    RawSourceGcCompatibility ceiling mark st pointer heap next root ∧
      SourceNodeResources ceiling (AssemblyLisp.collect st heap next) names := by
  have lower:=(raw_copy_source_ticks source).1
  obtain ⟨markBound,ticks⟩:=heap_collect_cost_ticks gc
  have peak : result.next≤ceiling.heap := by rw [nextEq] at ticks;omega
  exact ⟨⟨order,sourceFuel,result,source,heapEq,nextEq,rootEq,peak⟩,⟨by change next≤ceiling.heap;omega,atoms⟩⟩

/-- The parent application budget supplies child-call resources and the full
    raw GC certificate from exact finite source-copy identity. No post-child
    heap bound, per-node copy capacity, liveness or represented tree is a premise. -/
theorem raw_application_gc_certificate_from_entry_budget {metadata : PrimitiveSourceMetadata}
    {ceiling : EvaluationCeiling} {st st1 st2 : AssemblyLisp.EvalState}
    {arguments function environment values pointer root : Ptr}
    {firstEvents secondEvents : List X86.BiosEvent} {firstCost secondCost cost next sourceFuel : Nat}
    {before middle after : SourceNames} {heap : Heap} {result : CopyResult}
    (head : RawRecordNamedEvlisCost metadata st arguments environment st1 values firstEvents firstCost before middle)
    (tail : RawRecordNamedApplyCost metadata st1 function values environment st2 pointer secondEvents secondCost middle after)
    (gc : HeapCollectCost st.data.next st2.data.heap st2.data.next pointer heap next root cost)
    (source : copy st2.data.heap st.data.next sourceFuel st2.data.heap st2.data.next pointer=some result)
    (heapEq : heap=C.compactHeap result.heap st.data.next st2.data.next (result.next-st2.data.next))
    (nextEq : next=st.data.next+(result.next-st2.data.next))
    (rootEq : root=mapPtr (C.renumber st.data.next st2.data.next) result.root)
    (budget : st.data.next+(1+firstCost+secondCost+cost)≤ceiling.heap)
    (atoms : after.finish≤ceiling.atoms) :
    RawSourceGcCompatibility ceiling st.data.next st2 pointer heap next root ∧
      SourceNodeResources ceiling (AssemblyLisp.collect st2 heap next) after := by
  have first:=raw_record_named_evlis_heap_growth head
  have second:=raw_record_named_apply_heap_growth tail
  have budgets:=raw_application_source_budgets head tail gc budget
  exact raw_gc_certificate_from_source_budget gc source heapEq nextEq rootEq
    (by unfold RecordHeapGrowth at first second;omega) budgets.2.2.1 atoms

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.raw_gc_certificate_from_source_budget
#print axioms SectorLisp.WasmBridge.raw_application_gc_certificate_from_entry_budget
