import SectorLispWasm.RepairedRawEvaluationFiniteCollection
import SectorLispWasm.RepairedRawGcHeapCorrespondence

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm

/-- Two genuine collection outcomes preserve exact node/root/field identity
    through an explicit bijection; distinct physical layouts are not equated. -/
def MixedCollectionMatch (mark : Nat) (leftHeap : Heap) (leftNext : Nat) (leftRoot : Ptr)
    (rightHeap : Heap) (rightNext : Nat) (rightRoot : Ptr) : Prop :=
  ∃ shape, ∃ leftPlan rightPlan : Plan shape,
    leftNext=mark+shape.cells ∧ rightNext=mark+shape.cells ∧
    LaidOut mark leftHeap mark leftRoot leftPlan ∧ LaidOut mark rightHeap mark rightRoot rightPlan ∧
    mapPtr (relocate leftPlan rightPlan mark) leftRoot=rightRoot ∧
    (∀ address p q, (leftHeap address=some (p,q)) ↔
      rightHeap (relocate leftPlan rightPlan mark address)=
        some (mapPtr (relocate leftPlan rightPlan mark) p,mapPtr (relocate leftPlan rightPlan mark) q))

/-- Any original mixed-order GC cost matches the actual finite native copy.
    Root and every heap-field correspondence are derived from the two actual
    layouts and old-prefix closure, with no exact car-first source identity. -/
theorem mixed_finite_copy_match {mark base sourceFuel gcCost : Nat} {src leftHeap : Heap}
    {pointer leftRoot : Ptr} {leftNext : Nat} {r : CopyResult}
    (original : HeapCollectCost mark src base pointer leftHeap leftNext leftRoot gcCost)
    (source : copy src mark sourceFuel src base pointer=some r)
    (order : mark≤base) (closed : OldClosed src mark) :
    MixedCollectionMatch mark leftHeap leftNext leftRoot
      (C.compactHeap r.heap mark base (r.next-base)) (mark+(r.next-base))
      (mapPtr (C.renumber mark base) r.root) ∧ gcCost=1+3*(r.next-base) := by
  have right : C.HeapCollect mark src base pointer
      (C.compactHeap r.heap mark base (r.next-base)) (mark+(r.next-base))
      (mapPtr (C.renumber mark base) r.root) := .run (copy_logical_car_first source)
  obtain ⟨shape,leftPlan,rightPlan,leftCount,rightCount,leftLayout,rightLayout,fields⟩:=
    heap_collect_closed_field_bijection (heap_collect_cost_erases original) right order closed
  have root : mapPtr (relocate leftPlan rightPlan mark) leftRoot=mapPtr (C.renumber mark base) r.root := by
    rw [←laid_out_root_reference leftLayout,←laid_out_root_reference rightLayout]
    exact resolve_ref_relocate leftPlan rightPlan mark mark
      (by simpa only [Nat.zero_add] using root_ref_valid shape mark 0 (laid_out_old_bounds leftLayout)) (Nat.le_refl _)
  have ticks:=heap_collect_cost_ticks original
  exact ⟨⟨shape,leftPlan,rightPlan,leftCount,rightCount,leftLayout,rightLayout,root,fields⟩,by omega⟩

/-- Actual complete application20 constructs both evaluator children and
    native16, then returns through its real caller. An arbitrary original
    mixed-GC outcome is matched by root/field bijection and exact cost instead
    of an exact car-first heap certificate. The two same-contract child IHs,
    old-prefix closure, finite copy and peak capacity remain explicit. -/
theorem raw_evaluation_application_mixed_collected (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (profile : RepairedReader.EvaluatorCopyProfile env) (maximum : profile.runtime.maxPages=bounds.maxPages)
    (address : Nat) (binding : profile.runtime.inst.funcs[16]?=some address)
    (closure : profile.runtime.funcs[address]?=some
      (.funcNative profile.runtime.inst (.tf [.i32,.i32] [.i32]) [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body))
    (before middle after : SourceNames)
    (st st1 st2 : AssemblyLisp.EvalState) (function arguments environment values result leftRoot : Ptr)
    (leftHeap : Heap) (leftNext : Nat) (first second : List X86.BiosEvent)
    (firstCost secondCost gcCost : Nat) (ceiling : EvaluationCeiling)
    (firstSource : SourceTraceEffects st st1 first)
    (secondSource : SourceTraceEffects st1 st2 second)
    (gcSource : HeapCollectCost st.data.next st2.data.heap st2.data.next result leftHeap leftNext leftRoot gcCost)
    {sourceFuel : Nat} {r : CopyResult}
    (source : copy st2.data.heap st.data.next sourceFuel st2.data.heap st2.data.next result=some r)
    (order : st.data.next≤st2.data.next) (closed : OldClosed st2.data.heap st.data.next)
    (capacity : r.next≤ceiling.heap)
    (firstIH : RawRecordEvaluationSimulation env bounds b st st1 before middle values first firstCost ceiling
      (RepairedReader.evaluationCall 17 arguments environment))
    (secondIH : RawRecordEvaluationSimulation env bounds b st1 st2 middle after result second secondCost ceiling
      (RepairedReader.applyCall function values environment)) :
    let heap := C.compactHeap r.heap st.data.next st2.data.next (r.next-st2.data.next)
    let next := st.data.next+(r.next-st2.data.next)
    let root := mapPtr (C.renumber st.data.next st2.data.next) r.root
    MixedCollectionMatch st.data.next leftHeap leftNext leftRoot heap next root ∧
    RawRecordEvaluationSimulation env bounds b st (AssemblyLisp.collect st2 heap next) before after root (first++second)
      (firstCost+secondCost+gcCost) ceiling (RepairedReader.applicationCall function arguments environment) := by
  dsimp only
  obtain ⟨correspondence,costEq⟩:=mixed_finite_copy_match gcSource source order closed
  have actualCost : HeapCollectCost st.data.next st2.data.heap st2.data.next result
      (C.compactHeap r.heap st.data.next st2.data.next (r.next-st2.data.next))
      (st.data.next+(r.next-st2.data.next)) (mapPtr (C.renumber st.data.next st2.data.next) r.root) gcCost := by
    rw [costEq]
    exact .run (raw_copy_source_ticks source).2
  have compatibility : RawSourceGcCompatibility ceiling st.data.next st2 result
      (C.compactHeap r.heap st.data.next st2.data.next (r.next-st2.data.next))
      (st.data.next+(r.next-st2.data.next)) (mapPtr (C.renumber st.data.next st2.data.next) r.root) :=
    ⟨order,sourceFuel,r,source,rfl,rfl,rfl,capacity⟩
  have heapBound : st.data.next+(r.next-st2.data.next)≤ceiling.heap := by
    have lower:=(raw_copy_source_ticks source).1
    omega
  exact ⟨correspondence,raw_evaluation_application_finite_collected env bounds b profile maximum address binding closure
    before middle after st st1 st2 function arguments environment values result _ _ _ first second
    firstCost secondCost gcCost ceiling firstSource secondSource actualCost compatibility heapBound firstIH secondIH⟩

/-- Actual ordinary Eval22/native21/application20/native16 from either
    original mixed-GC allocation order. Every source node/root/field and exact
    original cost is matched; the real full raw state, fuel/steps, returned
    caller, memory growth and ordered observations come from the common
    simulation contract. Only the two Evlis/Apply IHs and ordinary finite-copy/
    prefix/resource duties remain; no target run/state is an oracle. -/
theorem raw_evaluation_ordinary_mixed_collected (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (profile : RepairedReader.EvaluatorCopyProfile env) (maximum : profile.runtime.maxPages=bounds.maxPages)
    (address : Nat) (binding : profile.runtime.inst.funcs[16]?=some address)
    (closure : profile.runtime.funcs[address]?=some
      (.funcNative profile.runtime.inst (.tf [.i32,.i32] [.i32]) [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body))
    (before middle after : SourceNames)
    (st st1 st2 : AssemblyLisp.EvalState) (function arguments environment values result leftRoot : Ptr)
    (leftHeap : Heap) (leftNext : Nat) (first second : List X86.BiosEvent)
    (firstCost secondCost gcCost : Nat) (ceiling : EvaluationCeiling)
    (firstSource : SourceTraceEffects st st1 first)
    (secondSource : SourceTraceEffects st1 st2 second)
    (gcSource : HeapCollectCost st.data.next st2.data.heap st2.data.next result leftHeap leftNext leftRoot gcCost)
    {sourceFuel : Nat} {r : CopyResult}
    (source : copy st2.data.heap st.data.next sourceFuel st2.data.heap st2.data.next result=some r)
    (order : st.data.next≤st2.data.next) (closed : OldClosed st2.data.heap st.data.next)
    (capacity : r.next≤ceiling.heap)
    (firstIH : RawRecordEvaluationSimulation env bounds b st st1 before middle values first firstCost ceiling
      (RepairedReader.evaluationCall 17 arguments environment))
    (secondIH : RawRecordEvaluationSimulation env bounds b st1 st2 middle after result second secondCost ceiling
      (RepairedReader.applyCall function values environment))
    (index : Nat) (node : AssemblyLisp.fetch st (.cell index)=some (function,arguments))
    (notQuote : function≠.atom 12) (notCond : function≠.atom 18) :
    let heap := C.compactHeap r.heap st.data.next st2.data.next (r.next-st2.data.next)
    let next := st.data.next+(r.next-st2.data.next)
    let root := mapPtr (C.renumber st.data.next st2.data.next) r.root
    MixedCollectionMatch st.data.next leftHeap leftNext leftRoot heap next root ∧
    RawRecordEvaluationSimulation env bounds b st (AssemblyLisp.collect st2 heap next) before after root (first++second)
      (1+(firstCost+secondCost+gcCost)) ceiling (RepairedReader.evaluationCall 22 (.cell index) environment) := by
  dsimp only
  obtain ⟨correspondence,application⟩:=raw_evaluation_application_mixed_collected env bounds b profile maximum address binding closure
    before middle after st st1 st2 function arguments environment values result leftRoot leftHeap leftNext first second
    firstCost secondCost gcCost ceiling firstSource secondSource gcSource source order closed capacity firstIH secondIH
  exact ⟨correspondence,raw_evaluation_ordinary_wrapper env bounds b before after st _ index
    function arguments environment _ (first++second) (firstCost+secondCost+gcCost) ceiling node notQuote notCond application⟩

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.mixed_finite_copy_match
#print axioms SectorLisp.WasmBridge.RawGcBoundary.raw_evaluation_application_mixed_collected
#print axioms SectorLisp.WasmBridge.RawGcBoundary.raw_evaluation_ordinary_mixed_collected
