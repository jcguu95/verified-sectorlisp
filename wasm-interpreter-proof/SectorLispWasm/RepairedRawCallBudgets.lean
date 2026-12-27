import SectorLispWasm.RepairedRawCallHeapGrowth

namespace SectorLisp.WasmBridge

/-- A complete application source tick budget supplies both child-call heap
budgets, the GC temporary copy-space bound and its compacted frontier bound.
The original mixed-order source GC and exact child states/costs are retained. -/
theorem raw_application_source_budgets {metadata : PrimitiveSourceMetadata}
    {st st1 st2 : AssemblyLisp.EvalState} {arguments function environment values result root : Ptr}
    {firstEvents secondEvents : List X86.BiosEvent} {firstCost secondCost gcCost next ceiling : Nat}
    {before middle after : SourceNames} {heap : Heap}
    (head : RawRecordNamedEvlisCost metadata st arguments environment st1 values firstEvents firstCost before middle)
    (tail : RawRecordNamedApplyCost metadata st1 function values environment st2 result secondEvents secondCost middle after)
    (gc : HeapCollectCost st.data.next st2.data.heap st2.data.next result heap next root gcCost)
    (budget : st.data.next + (1+firstCost+secondCost+gcCost) ≤ ceiling) :
    st.data.next + firstCost ≤ ceiling ∧ st1.data.next + secondCost ≤ ceiling ∧
      st2.data.next + gcCost ≤ ceiling ∧ st2.data.next + (next-st.data.next) ≤ ceiling ∧ next ≤ ceiling := by
  have first := raw_record_named_evlis_heap_growth head
  have second := raw_record_named_apply_heap_growth tail
  obtain ⟨lower,upper,copy⟩ := heap_collect_copy_space gc
  unfold RecordHeapGrowth at first second
  exact ⟨by omega,by omega,by omega,by omega,by omega⟩

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.raw_application_source_budgets
