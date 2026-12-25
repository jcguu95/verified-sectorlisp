import SectorLispWasm.RepairedCertifiedCarFirst
import SectorLispWasm.RepairedParsedEvalHeap

namespace SectorLisp.WasmBridge.RepairedReader.SourceHeap

/- These are derived postconditions for the SAME source certificate consumed
by the existing actual-WASM mutual simulation. Initial heap/environment duties
remain explicit; no post-heap, returned-tree or child-machine oracle is added.
This does not establish certificate existence or metadata/memory coherence. -/
theorem certified_eval_heap {metadata : PrimitiveSourceMetadata} {ceiling : EvaluationCeiling}
    {st out : EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : CertifiedEvalCost metadata ceiling st expression environment out result events cost before after) :
    EvalHeapDuty st out environment result :=
  eval_heap metadata (certified_eval_car_first source)

theorem certified_evlis_heap {metadata : PrimitiveSourceMetadata} {ceiling : EvaluationCeiling}
    {st out : EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : CertifiedEvlisCost metadata ceiling st expression environment out result events cost before after) :
    EvalHeapDuty st out environment result :=
  evlis_heap metadata (certified_evlis_car_first source)

theorem certified_evcon_heap {metadata : PrimitiveSourceMetadata} {ceiling : EvaluationCeiling}
    {st out : EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : CertifiedEvconCost metadata ceiling st expression environment out result events cost before after) :
    EvalHeapDuty st out environment result :=
  evcon_heap metadata (certified_evcon_car_first source)

theorem certified_apply_heap {metadata : PrimitiveSourceMetadata} {ceiling : EvaluationCeiling}
    {st out : EvalState} {function arguments environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : CertifiedApplyCost metadata ceiling st function arguments environment out result events cost before after) :
    EvalHeapDuty st out environment result :=
  apply_heap metadata (certified_apply_car_first source)

/-- Actual outer READ plus a certified root invocation derives the returned
finite source tree and heap invariants without supplying postconditions. The
same source certificate also remains available to actual-WASM simulation. -/
theorem parsed_certified_eval_heap (world : X86.BiosWorld)
    {parsed : AssemblyReader.ReaderState} {root : Ptr} {readEvents : List X86.BiosEvent}
    (readSource : AssemblyReader.Read browserReaderContext (InitialSource.reader world) parsed root readEvents)
    (replacement : Option (List X86.BiosKey)) {metadata : PrimitiveSourceMetadata}
    {ceiling : EvaluationCeiling} {out : EvalState} {result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : CertifiedEvalCost metadata ceiling (ParseBoundary.source parsed.eval replacement)
      root (.atom 0) out result events cost before after) :
    EvalHeapResult (ParseBoundary.source parsed.eval replacement) out result ∧
      ∃ tree,Represents out.data.heap result tree :=
  parsed_eval_heap world readSource replacement metadata (certified_eval_car_first source)

end SectorLisp.WasmBridge.RepairedReader.SourceHeap
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.certified_eval_heap
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.certified_evlis_heap
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.certified_evcon_heap
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.certified_apply_heap
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.parsed_certified_eval_heap
