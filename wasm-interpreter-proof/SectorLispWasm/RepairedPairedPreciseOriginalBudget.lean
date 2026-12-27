import SectorLispWasm.RepairedPairedOriginalBudget
import SectorLispWasm.RepairedExactEvaluationPrefix
import SectorLispWasm.RepairedPairedPreciseFrozenRead
import SectorLispWasm.RepairedOriginalSourceResources
import SectorLispWasm.RepairedPairedPreciseOriginalSourceOrdinary
import SectorLispWasm.RepairedPairedPreciseAnonymous
import SectorLispWasm.RepairedPairedPreciseFrozenRead

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm

/-- One original source entry budget derives the GC scratch frontier for
this complete actual caller. Both mixed orders, metadata and every PRINT alias
remain in its original children; no copy-identity compatibility is required. -/
theorem paired_precise_evaluation_application_original_budget (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings) (metadata : PrimitiveSourceMetadata)
    (profile : RepairedReader.EvaluatorCopyProfile env) (maximum : profile.runtime.maxPages=bounds.maxPages)
    (address : Nat) (binding : profile.runtime.inst.funcs[16]?=some address)
    (closure : profile.runtime.funcs[address]?=some
      (.funcNative profile.runtime.inst (.tf [.i32,.i32] [.i32]) [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body))
    (before middle after : SourceNames) (st st1 st2 : AssemblyLisp.EvalState)
    (function arguments environment values result root : Ptr) (heap : Heap) (next : Nat)
    (first second : List X86.BiosEvent) (firstCost secondCost gcCost : Nat) (ceiling : EvaluationCeiling)
    (valid : HeapInvariant st.data.heap st.data.next) (oldEnvironment : OldPtr st.data.next environment)
    (index : Nat) (node : AssemblyLisp.fetch st (.cell index)=some (function,arguments))
    (firstCostSource : NamedEvlisCost metadata st arguments environment st1 values first firstCost before middle)
    (secondCostSource : NamedApplyCost metadata st1 function values environment st2 result second secondCost middle after)
    (collection : HeapCollectCost st.data.next st2.data.heap st2.data.next result heap next root gcCost)
    (budget : st.data.next+(firstCost+secondCost+gcCost)≤ceiling.heap)
    (firstIH : PairedPreciseEvaluationSimulation env bounds b st st1 before middle values first firstCost ceiling
      (fun sigma => RepairedReader.evaluationCall 17 (mapPtr sigma arguments) (mapPtr sigma environment)))
    (secondIH : PairedPreciseEvaluationSimulation env bounds b st1 st2 middle after result second secondCost ceiling
      (fun sigma => RepairedReader.applyCall (mapPtr sigma function) (mapPtr sigma values) (mapPtr sigma environment))) :
    PairedPreciseEvaluationSimulation env bounds b st (AssemblyLisp.collect st2 heap next) before after root (first++second)
      (firstCost+secondCost+gcCost) ceiling
      (fun sigma => RepairedReader.applicationCall (mapPtr sigma function) (mapPtr sigma arguments) (mapPtr sigma environment)) := by
  have resources:=original_application_core_source_budgets firstCostSource secondCostSource collection budget
  exact paired_precise_evaluation_application_frozen_source env bounds b metadata profile maximum address binding closure
    before middle after st st1 st2 function arguments environment values result root heap next first second
    firstCost secondCost gcCost ceiling valid oldEnvironment index node firstCostSource secondCostSource collection
    resources.2.2.2.1 firstIH secondIH


/-- One original source entry budget derives the GC scratch frontier for
this complete actual caller. Both mixed orders, metadata and every PRINT alias
remain in its original children; no copy-identity compatibility is required. -/
theorem paired_precise_evaluation_ordinary_original_budget (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings) (metadata : PrimitiveSourceMetadata)
    (profile : RepairedReader.EvaluatorCopyProfile env) (maximum : profile.runtime.maxPages=bounds.maxPages)
    (address : Nat) (binding : profile.runtime.inst.funcs[16]?=some address)
    (closure : profile.runtime.funcs[address]?=some
      (.funcNative profile.runtime.inst (.tf [.i32,.i32] [.i32]) [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body))
    (before middle after : SourceNames) (st st1 st2 : AssemblyLisp.EvalState)
    (function arguments environment values result root : Ptr) (heap : Heap) (next : Nat)
    (first second : List X86.BiosEvent) (firstCost secondCost gcCost : Nat) (ceiling : EvaluationCeiling)
    (valid : HeapInvariant st.data.heap st.data.next) (oldEnvironment : OldPtr st.data.next environment)
    (index : Nat) (node : AssemblyLisp.fetch st (.cell index)=some (function,arguments))
    (notQuote : function≠.atom 12) (notCond : function≠.atom 18)
    (firstCostSource : NamedEvlisCost metadata st arguments environment st1 values first firstCost before middle)
    (secondCostSource : NamedApplyCost metadata st1 function values environment st2 result second secondCost middle after)
    (collection : HeapCollectCost st.data.next st2.data.heap st2.data.next result heap next root gcCost)
    (budget : st.data.next+(1+firstCost+secondCost+gcCost)≤ceiling.heap)
    (firstIH : PairedPreciseEvaluationSimulation env bounds b st st1 before middle values first firstCost ceiling
      (fun sigma => RepairedReader.evaluationCall 17 (mapPtr sigma arguments) (mapPtr sigma environment)))
    (secondIH : PairedPreciseEvaluationSimulation env bounds b st1 st2 middle after result second secondCost ceiling
      (fun sigma => RepairedReader.applyCall (mapPtr sigma function) (mapPtr sigma values) (mapPtr sigma environment))) :
    PairedPreciseEvaluationSimulation env bounds b st (AssemblyLisp.collect st2 heap next) before after root (first++second)
      (1+firstCost+secondCost+gcCost) ceiling
      (fun sigma => RepairedReader.evaluationCall 22 (.cell (sigma index)) (mapPtr sigma environment)) := by
  have resources:=original_application_source_budgets firstCostSource secondCostSource collection budget
  exact paired_precise_evaluation_ordinary_frozen_source env bounds b metadata profile maximum address binding closure
    before middle after st st1 st2 function arguments environment values result root heap next first second
    firstCost secondCost gcCost ceiling valid oldEnvironment index node notQuote notCond firstCostSource secondCostSource collection
    resources.2.2.2.1 firstIH secondIH


/-- The original two finite children and one parent budget derive the
final cons allocation capacity; no child or final capacity is assumed. -/
theorem paired_precise_evaluation_evlis_original_budget (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings) (metadata : PrimitiveSourceMetadata)
    (before middle after : SourceNames) (st stHead stTail : AssemblyLisp.EvalState)
    (arguments expression savedTail environment head tail : Ptr) (headEvents tailEvents : List X86.BiosEvent)
    (headCost tailCost : Nat) (ceiling : EvaluationCeiling)
    (different : arguments≠.atom 0) (found : AssemblyLisp.fetch st arguments=some (expression,savedTail))
    (valid : HeapInvariant st.data.heap st.data.next) (oldEnvironment : OldPtr st.data.next environment)
    (headSource : NamedEvalCost metadata st expression environment stHead head headEvents headCost before middle)
    (tailSource : NamedEvlisCost metadata stHead savedTail environment stTail tail tailEvents tailCost middle after)
    (budget : st.data.next+(2+headCost+tailCost)≤ceiling.heap)
    (headIH : PairedPreciseEvaluationSimulation env bounds b st stHead before middle head headEvents headCost ceiling
      (fun sigma => RepairedReader.evaluationCall 22 (mapPtr sigma expression) (mapPtr sigma environment)))
    (tailIH : PairedPreciseEvaluationSimulation env bounds b stHead stTail middle after tail tailEvents tailCost ceiling
      (fun sigma => RepairedReader.evaluationCall 17 (mapPtr sigma savedTail) (mapPtr sigma environment))) :
    PairedPreciseEvaluationSimulation env bounds b st (AssemblyLisp.alloc stTail head tail) before after (.cell stTail.data.next)
      (headEvents++tailEvents) (2+headCost+tailCost) ceiling
      (fun sigma => RepairedReader.evaluationCall 17 (mapPtr sigma arguments) (mapPtr sigma environment)) := by
  have headGrowth:=original_named_eval_heap_growth headSource
  have tailGrowth:=original_named_evlis_heap_growth tailSource
  have allocationBound : stTail.data.next+1≤ceiling.heap := by
    unfold RecordHeapGrowth at headGrowth tailGrowth
    omega
  exact paired_precise_evaluation_evlis_frozen_source env bounds b metadata before middle after st stHead stTail
    arguments expression savedTail environment head tail headEvents tailEvents headCost tailCost ceiling
    different found valid oldEnvironment headSource allocationBound headIH tailIH


/-- Pairlis allocation capacity follows from the original binding cost
and one Apply entry budget. The same full child contract and exact returns
are retained; source environment encoding remains explicit. -/
theorem paired_precise_evaluation_anonymous_original_budget (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings) (before after : SourceNames)
    (st out : AssemblyLisp.EvalState) (bindingOut : Lisp.State) (address : Nat)
    (arguments environment tag functionTail parameters savedBodyTail extended ignored bodyTail body bodyRest result : Ptr)
    (events : List X86.BiosEvent) (bindingCost childCost : Nat) (ceiling : EvaluationCeiling)
    (found : AssemblyLisp.fetch st (.cell address)=some (tag,functionTail))
    (tailFound : AssemblyLisp.fetch st functionTail=some (parameters,savedBodyTail))
    (binding : PairlisCost st.data parameters arguments environment bindingOut extended bindingCost)
    (current : AssemblyLisp.fetch {st with data:=bindingOut} functionTail=some (ignored,bodyTail))
    (bodyFound : AssemblyLisp.fetch {st with data:=bindingOut} bodyTail=some (body,bodyRest))
    (budget : st.data.next+(1+bindingCost+childCost)≤ceiling.heap) (encoded : Encodable environment)
    (valid : HeapInvariant st.data.heap st.data.next) (oldEnvironment : OldPtr st.data.next environment)
    (child : PairedPreciseEvaluationSimulation env bounds b {st with data:=bindingOut} out before after result events childCost ceiling
      (fun sigma => RepairedReader.evaluationCall 22 (mapPtr sigma body) (mapPtr sigma extended))) :
    PairedPreciseEvaluationSimulation env bounds b st out before after result events (1+bindingCost+childCost) ceiling
      (fun sigma => RepairedReader.applyCall (.cell (sigma address)) (mapPtr sigma arguments) (mapPtr sigma environment)) := by
  have growth:=pairlis_heap_growth binding
  have bindingBound : bindingOut.next≤ceiling.heap := by omega
  exact paired_precise_evaluation_anonymous env bounds b before after st out bindingOut address arguments environment tag
    functionTail parameters savedBodyTail extended ignored bodyTail body bodyRest result events bindingCost childCost
    ceiling found tailFound binding current bodyFound bindingBound encoded valid oldEnvironment child


/-- The exact original frozen READ source cost and one entry budget
derive its final heap capacity for complete Apply19/native31. The original
metadata, protected source domain and final atom capacity are retained. -/
theorem paired_precise_evaluation_frozen_read_original_budget (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    {metadata : PrimitiveSourceMetadata} {st out : AssemblyLisp.EvalState} {before after : SourceNames}
    {arguments first tail environment result : Ptr} {events : List X86.BiosEvent} {cost symbol : Nat}
    (source : NamedReadCost metadata st arguments first environment out result events cost before after)
    (kind : AssemblyLisp.builtinKind symbol=.read) (found : AssemblyLisp.fetch st arguments=some (first,tail))
    (ceiling : EvaluationCeiling) (budget : st.data.next+(cost+1)≤ceiling.heap) (atomBound : after.finish≤ceiling.atoms)
    (below : ∀ symbol p q,st.atomicFields symbol=some (p,q) → symbol+3<before.finish) :
    PairedPreciseEvaluationSimulation env bounds b st out before after result events (cost+1) ceiling
      (fun sigma => RepairedReader.applyCall (.atom symbol) (mapPtr sigma arguments) (mapPtr sigma environment)) := by
  have growth:=original_named_read_heap_growth source
  have heapBound : out.data.next≤ceiling.heap := by
    unfold RecordHeapGrowth at growth
    omega
  exact paired_precise_evaluation_frozen_read env bounds b source kind found ceiling heapBound atomBound below

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evaluation_application_original_budget
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evaluation_ordinary_original_budget
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evaluation_evlis_original_budget
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evaluation_anonymous_original_budget
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evaluation_frozen_read_original_budget
