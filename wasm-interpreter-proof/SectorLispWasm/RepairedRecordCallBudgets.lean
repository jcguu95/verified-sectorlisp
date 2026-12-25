import SectorLispWasm.RepairedRecordCallHeapGrowth
import SectorLispWasm.RepairedRecordGcCertificate
import SectorLispWasm.RepairedRecordMixedEvalHeapInvariant

namespace SectorLisp.WasmBridge

/-- A complete application source tick budget supplies both child-call heap
budgets, the GC temporary copy-space bound and its compacted frontier bound.
The original mixed-order source GC and exact child states/costs are retained. -/
theorem application_source_budgets {metadata : PrimitiveSourceMetadata}
    {st st1 st2 : AssemblyLisp.EvalState} {arguments function environment values result root : Ptr}
    {firstEvents secondEvents : List X86.BiosEvent} {firstCost secondCost gcCost next ceiling : Nat}
    {before middle after : SourceNames} {heap : Heap}
    (head : RecordNamedEvlisCost metadata st arguments environment st1 values firstEvents firstCost before middle)
    (tail : RecordNamedApplyCost metadata st1 function values environment st2 result secondEvents secondCost middle after)
    (gc : HeapCollectCost st.data.next st2.data.heap st2.data.next result heap next root gcCost)
    (budget : st.data.next + (1+firstCost+secondCost+gcCost) ≤ ceiling) :
    st.data.next + firstCost ≤ ceiling ∧ st1.data.next + secondCost ≤ ceiling ∧
      st2.data.next + gcCost ≤ ceiling ∧ st2.data.next + (next-st.data.next) ≤ ceiling ∧ next ≤ ceiling := by
  have first := record_named_evlis_heap_growth head
  have second := record_named_apply_heap_growth tail
  obtain ⟨lower,upper,copy⟩ := heap_collect_copy_space gc
  unfold RecordHeapGrowth at first second
  exact ⟨by omega,by omega,by omega,by omega,by omega⟩

/-- At the actual application GC node, derive its complete source GC and
final resource certificates from the parent source budget. Representation,
temporary copy capacity and per-node GC budget are not separate premises.
The exact matching car-first source collection remains explicit. This does
not assert arbitrary mixed-order identity equality or a machine execution. -/
theorem application_gc_certificate_from_call_budget {metadata : PrimitiveSourceMetadata}
    {ceiling : EvaluationCeiling} {st st1 st2 : AssemblyLisp.EvalState}
    {arguments function environment values result root : Ptr}
    {firstEvents secondEvents : List X86.BiosEvent} {firstCost secondCost gcCost next : Nat}
    {before middle after : SourceNames} {heap : Heap}
    (head : RecordNamedEvlisCost metadata st arguments environment st1 values firstEvents firstCost before middle)
    (tail : RecordNamedApplyCost metadata st1 function values environment st2 result secondEvents secondCost middle after)
    (gc : HeapCollectCost st.data.next st2.data.heap st2.data.next result heap next root gcCost)
    (valid : HeapInvariant st2.data.heap st2.data.next) (live : OldPtr st2.data.next result)
    (carFirst : AssemblyLisp.CarFirstHeapCollect st.data.next st2.data.heap st2.data.next result heap next root)
    (budget : st.data.next + (1+firstCost+secondCost+gcCost) ≤ ceiling.heap)
    (atoms : after.finish ≤ ceiling.atoms) :
    SourceGcCompatibility ceiling st.data.next st2 result heap next root ∧
      SourceNodeResources ceiling (AssemblyLisp.collect st2 heap next) after := by
  have first := record_named_evlis_heap_growth head
  have second := record_named_apply_heap_growth tail
  have budgets := application_source_budgets head tail gc budget
  apply application_gc_certificate_from_source valid live
    (by unfold RecordHeapGrowth at first second;omega) gc carFirst budgets.2.2.1 atoms

/-- The parent's initial source heap and live environment derive the child
heap validity and result liveness too. No post-child invariant, represented
result tree or per-node copy-space budget is a premise. Exact source metadata,
the matching car-first GC identity and the parent's finite budget remain
explicit; full certificate/annotation existence is not asserted. -/
theorem application_gc_certificate_from_entry {metadata : PrimitiveSourceMetadata}
    {ceiling : EvaluationCeiling} {st st1 st2 : AssemblyLisp.EvalState}
    {arguments function environment values result root : Ptr}
    {firstEvents secondEvents : List X86.BiosEvent} {firstCost secondCost gcCost next : Nat}
    {before middle after : SourceNames} {heap : Heap}
    (head : RecordNamedEvlisCost metadata st arguments environment st1 values firstEvents firstCost before middle)
    (tail : RecordNamedApplyCost metadata st1 function values environment st2 result secondEvents secondCost middle after)
    (gc : HeapCollectCost st.data.next st2.data.heap st2.data.next result heap next root gcCost)
    (valid : HeapInvariant st.data.heap st.data.next)
    (atomic : RepairedReader.SourceHeap.AtomicAtoms st) (liveEnvironment : OldPtr st.data.next environment)
    (carFirst : AssemblyLisp.CarFirstHeapCollect st.data.next st2.data.heap st2.data.next result heap next root)
    (budget : st.data.next + (1+firstCost+secondCost+gcCost) ≤ ceiling.heap)
    (atoms : after.finish ≤ ceiling.atoms) :
    SourceGcCompatibility ceiling st.data.next st2 result heap next root ∧
      SourceNodeResources ceiling (AssemblyLisp.collect st2 heap next) after := by
  have first := RepairedReader.SourceHeap.RecordMixedHeap.evlis_heap metadata
    (record_named_evlis_original head) valid atomic liveEnvironment
  have second := RepairedReader.SourceHeap.RecordMixedHeap.apply_heap metadata
    (record_named_apply_original tail) first.valid (first.atoms atomic)
    (oldPtr_mono first.growth liveEnvironment)
  exact application_gc_certificate_from_call_budget head tail gc second.valid second.live carFirst budget atoms

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.application_source_budgets
#print axioms SectorLisp.WasmBridge.application_gc_certificate_from_call_budget
#print axioms SectorLisp.WasmBridge.application_gc_certificate_from_entry
