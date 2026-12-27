import SectorLispWasm.RepairedPairedEvlis
import SectorLispWasm.RepairedPairedEvconCases
import SectorLispWasm.RepairedPairedApplication
import SectorLispWasm.RepairedRecordMixedEvalHeapInvariant
import SectorLispWasm.RepairedRecordNamedSourceProperties

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm

/-- A successful original fetch supplies pointer liveness from source heap
validity. No allocated-cell premise, target heap window or atom map equality is
required. Atomic pointers are old independently of whether fields are defined. -/
theorem source_fetch_pointer_live {st : AssemblyLisp.EvalState} {pointer p q : Ptr}
    (valid : HeapInvariant st.data.heap st.data.next)
    (found : AssemblyLisp.fetch st pointer=some (p,q)) : OldPtr st.data.next pointer := by
  cases pointer with
  | atom symbol => trivial
  | cell address => exact (SourceHeap.fields_live valid found).1

/-- Original all18 source heap preservation and source I/O derive the saved
tail/head pointers, frontier growth and head trace for actual native17/alloc12.
The SAME two general child IHs remain; source allocation capacity stays explicit.
Neither original GC order nor partial atomic fields are restricted. -/
theorem paired_evaluation_evlis_source (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings) (metadata : PrimitiveSourceMetadata)
    (before middle after : SourceNames) (st stHead stTail : AssemblyLisp.EvalState)
    (arguments expression savedTail environment head tail : Ptr) (headEvents tailEvents : List X86.BiosEvent)
    (headCost tailCost : Nat) (ceiling : EvaluationCeiling)
    (different : arguments≠.atom 0) (found : AssemblyLisp.fetch st arguments=some (expression,savedTail))
    (valid : HeapInvariant st.data.heap st.data.next) (oldEnvironment : OldPtr st.data.next environment)
    (headSource : RecordNamedEvalCost metadata st expression environment stHead head headEvents headCost before middle)
    (allocationBound : stTail.data.next+1≤ceiling.heap)
    (headIH : PairedEvaluationSimulation env bounds b st stHead before middle head headEvents headCost ceiling
      (fun sigma => RepairedReader.evaluationCall 22 (mapPtr sigma expression) (mapPtr sigma environment)))
    (tailIH : PairedEvaluationSimulation env bounds b stHead stTail middle after tail tailEvents tailCost ceiling
      (fun sigma => RepairedReader.evaluationCall 17 (mapPtr sigma savedTail) (mapPtr sigma environment))) :
    PairedEvaluationSimulation env bounds b st (AssemblyLisp.alloc stTail head tail) before after (.cell stTail.data.next)
      (headEvents++tailEvents) (2+headCost+tailCost) ceiling
      (fun sigma => RepairedReader.evaluationCall 17 (mapPtr sigma arguments) (mapPtr sigma environment)) := by
  intro actual sigma fuel steps pending hits s m caller w dynamic paired inputs
  have oldTail:=(SourceHeap.evaluator_fetch_live valid paired.atoms found).2
  have headHeap:=SourceHeap.RecordMixedHeap.eval_heap metadata (record_named_eval_original headSource)
    valid paired.atoms oldEnvironment
  exact paired_evaluation_evlis_cons env bounds b before middle after st stHead stTail arguments expression savedTail
    environment head tail headEvents tailEvents headCost tailCost ceiling different found oldTail oldEnvironment
    headHeap.live headHeap.growth (record_named_eval_source_trace headSource) allocationBound headIH tailIH
    actual sigma fuel steps pending hits s m caller w dynamic paired inputs

/-- Original predicate source heap preservation and I/O derive old clauses,
frontier growth and trace for actual selected Evcon. The SAME two general child
IHs construct both actual calls and returns; no source frontier/trace is assumed. -/
theorem paired_evaluation_evcon_selected_source (env : RepairedReader.CurrentEvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings) (metadata : PrimitiveSourceMetadata)
    (before namedMiddle after : SourceNames)
    (st middle out : AssemblyLisp.EvalState)
    (clauses environment oldClause oldTail test payload predicate clause tail ignored bodyTail body bodyRest result : Ptr)
    (first second : List X86.BiosEvent) (predicateCost childCost : Nat) (ceiling : EvaluationCeiling)
    (node : AssemblyLisp.fetch st clauses=some (oldClause,oldTail))
    (found : AssemblyLisp.fetch st oldClause=some (test,payload))
    (valid : HeapInvariant st.data.heap st.data.next) (oldEnvironment : OldPtr st.data.next environment)
    (predicateCostSource : RecordNamedEvalCost metadata st test environment middle predicate first predicateCost before namedMiddle)
    (different : predicate≠.atom 0) (current : AssemblyLisp.fetch middle clauses=some (clause,tail))
    (clauseFound : AssemblyLisp.fetch middle clause=some (ignored,bodyTail))
    (bodyFound : AssemblyLisp.fetch middle bodyTail=some (body,bodyRest))
    (predicateIH : PairedEvaluationSimulation env.toEvaluatorRuntime bounds b st middle before namedMiddle predicate first predicateCost ceiling
      (fun sigma => RepairedReader.evaluationCall 22 (mapPtr sigma test) (mapPtr sigma environment)))
    (bodyIH : PairedEvaluationSimulation env.toEvaluatorRuntime bounds b middle out namedMiddle after result second childCost ceiling
      (fun sigma => RepairedReader.evaluationCall 22 (mapPtr sigma body) (mapPtr sigma environment))) :
    PairedEvaluationSimulation env.toEvaluatorRuntime bounds b st out before after result (first++second)
      (1+predicateCost+childCost) ceiling
      (fun sigma => RepairedReader.evaluationCall 18 (mapPtr sigma clauses) (mapPtr sigma environment)) := by
  intro actual sigma fuel steps pending hits s m caller w dynamic paired inputs
  have oldClauses:=source_fetch_pointer_live valid node
  have predicateHeap:=SourceHeap.RecordMixedHeap.eval_heap metadata (record_named_eval_original predicateCostSource)
    valid paired.atoms oldEnvironment
  exact paired_evaluation_evcon_selected env bounds b before namedMiddle after st middle out clauses environment oldClause oldTail test payload
    predicate clause tail ignored bodyTail body bodyRest result first second predicateCost childCost ceiling node found oldClauses oldEnvironment
    predicateHeap.growth (record_named_eval_source_trace predicateCostSource) different current clauseFound bodyFound predicateIH bodyIH
    actual sigma fuel steps pending hits s m caller w dynamic paired inputs

/-- Original predicate source heap preservation and I/O derive old clauses,
frontier growth and trace for actual skipped Evcon. The SAME two general child
IHs construct both actual calls and returns; no source frontier/trace is assumed. -/
theorem paired_evaluation_evcon_skipped_source (env : RepairedReader.CurrentEvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings) (metadata : PrimitiveSourceMetadata)
    (before namedMiddle after : SourceNames)
    (st middle out : AssemblyLisp.EvalState) (clauses environment oldClause oldTail test payload clause tail result : Ptr)
    (first second : List X86.BiosEvent) (predicateCost childCost : Nat) (ceiling : EvaluationCeiling)
    (node : AssemblyLisp.fetch st clauses=some (oldClause,oldTail))
    (found : AssemblyLisp.fetch st oldClause=some (test,payload))
    (valid : HeapInvariant st.data.heap st.data.next) (oldEnvironment : OldPtr st.data.next environment)
    (predicateCostSource : RecordNamedEvalCost metadata st test environment middle (.atom 0) first predicateCost before namedMiddle)
    (current : AssemblyLisp.fetch middle clauses=some (clause,tail))
    (predicateIH : PairedEvaluationSimulation env.toEvaluatorRuntime bounds b st middle before namedMiddle (.atom 0) first predicateCost ceiling
      (fun sigma => RepairedReader.evaluationCall 22 (mapPtr sigma test) (mapPtr sigma environment)))
    (tailIH : PairedEvaluationSimulation env.toEvaluatorRuntime bounds b middle out namedMiddle after result second childCost ceiling
      (fun sigma => RepairedReader.evaluationCall 18 (mapPtr sigma tail) (mapPtr sigma environment))) :
    PairedEvaluationSimulation env.toEvaluatorRuntime bounds b st out before after result (first++second)
      (1+predicateCost+childCost) ceiling
      (fun sigma => RepairedReader.evaluationCall 18 (mapPtr sigma clauses) (mapPtr sigma environment)) := by
  intro actual sigma fuel steps pending hits s m caller w dynamic paired inputs
  have oldClauses:=source_fetch_pointer_live valid node
  have predicateHeap:=SourceHeap.RecordMixedHeap.eval_heap metadata (record_named_eval_original predicateCostSource)
    valid paired.atoms oldEnvironment
  exact paired_evaluation_evcon_skipped env bounds b before namedMiddle after st middle out clauses environment oldClause oldTail test payload
    clause tail result first second predicateCost childCost ceiling node found oldClauses oldEnvironment
    predicateHeap.growth (record_named_eval_source_trace predicateCostSource) current predicateIH tailIH
    actual sigma fuel steps pending hits s m caller w dynamic paired inputs

/-- Both original all18 children derive saved function liveness, source
frontiers, current old-prefix closure and both I/O traces for native20/native16.
The source peak bound remains explicit; full pairing/maps and both callers are
constructed through the SAME general child contracts without GC identity duty. -/
theorem paired_evaluation_application_source (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings) (metadata : PrimitiveSourceMetadata)
    (profile : RepairedReader.EvaluatorCopyProfile env) (maximum : profile.runtime.maxPages=bounds.maxPages)
    (address : Nat) (binding : profile.runtime.inst.funcs[16]?=some address)
    (closure : profile.runtime.funcs[address]?=some
      (.funcNative profile.runtime.inst (.tf [.i32,.i32] [.i32]) [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body))
    (before middle after : SourceNames) (st st1 st2 : AssemblyLisp.EvalState)
    (function arguments environment values result root : Ptr) (heap : Heap) (next : Nat)
    (first second : List X86.BiosEvent) (firstCost secondCost gcCost : Nat) (ceiling : EvaluationCeiling)
    (valid : HeapInvariant st.data.heap st.data.next) (oldEnvironment : OldPtr st.data.next environment)
    (index : Nat) (node : AssemblyLisp.fetch st (.cell index)=some (function,arguments))
    (firstCostSource : RecordNamedEvlisCost metadata st arguments environment st1 values first firstCost before middle)
    (secondCostSource : RecordNamedApplyCost metadata st1 function values environment st2 result second secondCost middle after)
    (collection : HeapCollectCost st.data.next st2.data.heap st2.data.next result heap next root gcCost)
    (peak : st2.data.next+(next-st.data.next)≤ceiling.heap)
    (firstIH : PairedEvaluationSimulation env bounds b st st1 before middle values first firstCost ceiling
      (fun sigma => RepairedReader.evaluationCall 17 (mapPtr sigma arguments) (mapPtr sigma environment)))
    (secondIH : PairedEvaluationSimulation env bounds b st1 st2 middle after result second secondCost ceiling
      (fun sigma => RepairedReader.applyCall (mapPtr sigma function) (mapPtr sigma values) (mapPtr sigma environment))) :
    PairedEvaluationSimulation env bounds b st (AssemblyLisp.collect st2 heap next) before after root (first++second)
      (firstCost+secondCost+gcCost) ceiling
      (fun sigma => RepairedReader.applicationCall (mapPtr sigma function) (mapPtr sigma arguments) (mapPtr sigma environment)) := by
  intro actual sigma fuel steps pending hits s m caller w dynamic paired inputs
  have oldFunction:=(SourceHeap.evaluator_fetch_live valid paired.atoms node).1
  have firstHeap:=SourceHeap.RecordMixedHeap.evlis_heap metadata (record_named_evlis_original firstCostSource)
    valid paired.atoms oldEnvironment
  have secondHeap:=SourceHeap.RecordMixedHeap.apply_heap metadata (record_named_apply_original secondCostSource)
    firstHeap.valid firstHeap.atomic (oldPtr_mono firstHeap.growth oldEnvironment)
  have frontier2:=Nat.le_trans firstHeap.growth secondHeap.growth
  have closed:=heapOrdered_oldClosed secondHeap.valid.ordered st.data.next
  exact paired_evaluation_application env bounds b profile maximum address binding closure before middle after st st1 st2
    function arguments environment values result root heap next first second firstCost secondCost gcCost ceiling
    oldFunction oldEnvironment firstHeap.growth frontier2 (record_named_evlis_source_trace firstCostSource)
    (record_named_apply_source_trace secondCostSource) collection closed peak firstIH secondIH
    actual sigma fuel steps pending hits s m caller w dynamic paired inputs

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.source_fetch_pointer_live
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_evaluation_evlis_source
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_evaluation_evcon_selected_source
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_evaluation_evcon_skipped_source
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_evaluation_application_source
