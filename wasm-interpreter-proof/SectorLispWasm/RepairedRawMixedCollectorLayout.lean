import SectorLispWasm.RepairedRawGcCompactedLayout
import SectorLispWasm.RepairedRawGcPointerPermutation
import SectorLispWasm.RepairedRawGcHeapCorrespondence
import SectorLispWasm.RepairedRawFiniteCollectorSimulation

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm RawGcBoundary

/-- An arbitrary finite original mixed-order GC constructs the actual native16
    car-first execution with the same root, frontier, exact tick cost and visited
    allocation plan and a bijection between copied node occurrences. Full actual
    raw memory/state and ordered I/O are retained.
    Every new-region heap field fetch is related in both directions by that
    bijection. The actual returned heap is itself an admitted original GC
    outcome. Global heap fields are related when old-prefix closure is supplied;
    raw atomic fields and full recursive evaluator transport remain open. -/
theorem raw_mixed_collect_layout_simulation {env : EvaluatorRuntime} {bounds : ScanBounds}
    (profile : EvaluatorCopyProfile env) (maximum : profile.runtime.maxPages=bounds.maxPages)
    {st : AssemblyLisp.EvalState} {names : SourceNames} {ceiling : EvaluationCeiling}
    {fuel cost mark next : Nat} {pointer root : Ptr} {heap : Heap}
    {steps pending hits : I32} {s : StoreRecord} {m : Memory} {caller : Frame}
    {w : HostWorld} {dynamic : List (Nat × List X86.Byte)}
    (inputs : RawRecordEvaluationInputs env bounds st [] cost ceiling names fuel steps pending hits s caller m w dynamic)
    (source : HeapCollectCost mark st.data.heap st.data.next pointer heap next root cost)
    (encoded : Encodable pointer) (order : mark≤st.data.next)
    (budget : st.data.next+cost≤ceiling.heap)
    (b : HostBindings) (address : Nat) (binding : profile.runtime.inst.funcs[16]?=some address)
    (closure : profile.runtime.funcs[address]?=some
      (.funcNative profile.runtime.inst (.tf [.i32,.i32] [.i32]) [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body)) :
    ∃ actualHeap shape, ∃ sourcePlan actualPlan : Plan shape, ∃ actions s' m' w',
      BrowserRun b actions ⟨s,caller,[const32 (BitVec.ofNat 32 mark),const32 (runtimeWord pointer),.basic (.call 16)],w⟩
        ⟨s',caller,[const32 (runtimeWord root)],w'⟩ ∧
      RawRecordEvaluationState env bounds (AssemblyLisp.collect st actualHeap next) names
        (fuel-cost) (steps+BitVec.ofNat 32 cost) pending hits s' m' dynamic ∧
      Encodable root ∧ lengthMem m≤lengthMem m' ∧ EvaluationEffects w w' [] ∧ ScanInput w' st.world.keys ∧
      C.HeapCollect mark st.data.heap st.data.next pointer actualHeap next root ∧
      LaidOut mark heap mark root sourcePlan ∧ LaidOut mark actualHeap mark root actualPlan ∧
      Function.Injective (relocate sourcePlan actualPlan mark) ∧
      Function.Surjective (relocate sourcePlan actualPlan mark) ∧
      (∀ (address : Nat) (p q : Ptr), mark≤address → address<next →
        Iff (heap address=some (p,q)) (actualHeap (relocate sourcePlan actualPlan mark address)=
          some (mapPtr (relocate sourcePlan actualPlan mark) p,mapPtr (relocate sourcePlan actualPlan mark) q))) ∧
      (OldClosed st.data.heap mark → ∀ (address : Nat) (p q : Ptr),
        Iff (heap address=some (p,q)) (actualHeap (relocate sourcePlan actualPlan mark address)=
          some (mapPtr (relocate sourcePlan actualPlan mark) p,mapPtr (relocate sourcePlan actualPlan mark) q))) := by
  have fresh : RawGcBoundary.FreshFrom st.data.heap st.data.next := by
    intro index bound
    cases found : st.data.heap index with
    | none => rfl
    | some cell =>
      rcases cell with ⟨p,q⟩
      have domain:=inputs.state.memory.domain index p q found
      omega
  have original:=heap_collect_cost_erases source
  obtain ⟨sourceFuel,result,copied,nextEq,rootEq⟩:=heap_collect_has_finite_car_first original fresh order
  have count:=(raw_copy_source_ticks copied).1
  obtain ⟨markBound,ticks⟩:=heap_collect_cost_ticks source
  have costEq : cost=1+3*(result.next-st.data.next) := by omega
  have capacity : result.next≤ceiling.heap := by omega
  obtain ⟨actions,s',m',w',run,state,encoded',growth,effects,input⟩:=raw_finite_collect_simulation
    profile maximum inputs copied costEq encoded order capacity b address binding closure
  have actual : C.HeapCollect mark st.data.heap st.data.next pointer
      (C.compactHeap result.heap mark st.data.next (result.next-st.data.next))
      (mark+(result.next-st.data.next)) (mapPtr (C.renumber mark st.data.next) result.root) :=
    .run (copy_logical_car_first copied)
  obtain ⟨shape,sourcePlan,actualPlan,sourceCount,actualCount,originalLayout,actualLayout,injective,surjective⟩:=
    heap_collect_node_bijection original actual order
  rw [←rootEq] at actualLayout
  rw [←rootEq] at run encoded'
  rw [←nextEq] at state
  rw [←nextEq,←rootEq] at actual
  refine ⟨_,shape,sourcePlan,actualPlan,actions,s',m',w',run,state,encoded',growth,effects,input,
    actual,originalLayout,actualLayout,injective,surjective,?_,?_⟩
  · intro address p q lower upper
    rw [sourceCount] at upper
    exact laid_out_new_region_fetch_iff originalLayout actualLayout (Nat.le_refl _) lower upper
  · intro closed address p q
    have sourceOld:=heap_collect_old_agree original order
    have actualOld:=heap_collect_old_agree actual order
    have sourceFresh:=heap_collect_fresh original
    have actualFresh:=heap_collect_fresh actual
    rw [sourceCount] at sourceFresh actualFresh
    constructor
    · exact laid_out_closed_heap_fetch originalLayout actualLayout sourceOld actualOld sourceFresh closed
    · intro found
      have matched:=laid_out_closed_heap_fetch actualLayout originalLayout actualOld sourceOld actualFresh closed found
      simpa only [relocate_inverse,relocate_pointer_inverse] using matched

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.raw_mixed_collect_layout_simulation
