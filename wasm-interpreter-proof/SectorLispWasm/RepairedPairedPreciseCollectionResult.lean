import SectorLispWasm.RepairedPreciseSavedCollector
import SectorLispWasm.RepairedPairedCollectionResult
import SectorLispWasm.RepairedExactEvaluationPrefix
import SectorLispWasm.RepairedPairedEvaluationSimulation

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm

/-- Every finite original mixed collection constructs native16 and the SAME
full paired result used by the recursive children. The result retains the parent
entry mark, not the larger GC-entry frontier: collections may move the intervening
allocations. Incoming prefix continuity and actual collection continuity compose.
Actual RawInputs derive freshness; source cut/closure/order and peak remain explicit.
No finite target copy, final target state, collector IH or future run is assumed. -/
theorem paired_precise_collection_result {env : RepairedReader.EvaluatorRuntime} {bounds : ScanBounds}
    (profile : RepairedReader.EvaluatorCopyProfile env) (maximum : profile.runtime.maxPages=bounds.maxPages)
    {origin source actual : AssemblyLisp.EvalState} {heap : Heap} {names : SourceNames} {ceiling : EvaluationCeiling}
    {fuel cost next : Nat} {pointer root : Ptr} {initial sigma : Nat → Nat}
    {steps pending hits : I32} {s : StoreRecord} {m : Memory} {caller : Frame}
    {w : HostWorld} {dynamic : List (Nat × List X86.Byte)}
    (paired : PairedEvaluationState source actual sigma names)
    (saved : SavedPairMap origin.data.next initial sigma)
    (inputs : RawRecordExactEvaluationInputs env bounds actual [] cost ceiling names fuel steps pending hits s caller m w dynamic)
    (cut : ∀ address, sigma address<origin.data.next ↔ address<origin.data.next)
    (order : origin.data.next≤source.data.next) (closed : OldClosed source.data.heap origin.data.next)
    (collection : HeapCollectCost origin.data.next source.data.heap source.data.next pointer heap next root cost)
    (encoded : Encodable (mapPtr sigma pointer))
    (peak : source.data.next+(next-origin.data.next)≤ceiling.heap)
    (b : HostBindings) (address : Nat) (binding : profile.runtime.inst.funcs[16]?=some address)
    (closure : profile.runtime.funcs[address]?=some
      (.funcNative profile.runtime.inst (.tf [.i32,.i32] [.i32]) [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body)) :
    PairedEvaluationResult env bounds b origin (AssemblyLisp.collect source heap next) initial names root [] cost ceiling
      [const32 (BitVec.ofNat 32 origin.data.next),const32 (runtimeWord (mapPtr sigma pointer)),.basic (.call 16)]
      fuel steps s caller m w := by
  have sourcePair : HeapPairing ⟨source.data.heap,actual.data.next⟩ actual.data sigma := by
    rw [←paired.heap.nextEq]
    exact paired.heap
  have actualOrder : origin.data.next≤actual.data.next := by rwa [←paired.heap.nextEq]
  have actualCollection : HeapCollectCost origin.data.next source.data.heap actual.data.next pointer heap next root cost := by
    rwa [←paired.heap.nextEq]
  have actualPeak : actual.data.next+(next-origin.data.next)≤ceiling.heap := by rwa [←paired.heap.nextEq]
  obtain ⟨tau,targetHeap,actions,s',m',w',run,state,heapPair,collectionSaved,rootValid,heapBound,atomBound,
      growth,effects,input⟩:=raw_precise_paired_collect_saved profile maximum inputs sourcePair cut actualOrder closed
    actualCollection encoded actualPeak b address binding closure
  have finalPair : PairedEvaluationState (AssemblyLisp.collect source heap next)
      (AssemblyLisp.collect actual targetHeap next) tau names :=
    ⟨heapPair,paired.cache,paired.world,paired.included,paired.atoms⟩
  refine ⟨_,tau,finalPair,saved_pair_map_trans saved collectionSaved,?_⟩
  exact ⟨actions,s',m',w',pending,hits,dynamic,run,state,heapBound,atomBound,rootValid,growth,effects,input⟩

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_collection_result
