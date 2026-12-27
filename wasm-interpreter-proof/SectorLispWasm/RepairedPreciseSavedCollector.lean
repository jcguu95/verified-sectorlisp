import SectorLispWasm.RepairedSavedPairing
import SectorLispWasm.RepairedExactEvaluationPrefix
import SectorLispWasm.RepairedRawPreciseFiniteCollectorSimulation
import SectorLispWasm.RepairedPairedPrimitives

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm

theorem raw_precise_paired_collect_saved {env : RepairedReader.EvaluatorRuntime} {bounds : ScanBounds}
    (profile : RepairedReader.EvaluatorCopyProfile env) (maximum : profile.runtime.maxPages=bounds.maxPages)
    {st : AssemblyLisp.EvalState} {src heap : Heap} {names : SourceNames} {ceiling : EvaluationCeiling}
    {fuel cost mark next : Nat} {pointer root : Ptr} {sigma : Nat → Nat}
    {steps pending hits : I32} {s : StoreRecord} {m : Memory} {caller : Frame}
    {w : HostWorld} {dynamic : List (Nat × List X86.Byte)}
    (inputs : RawRecordExactEvaluationInputs env bounds st [] cost ceiling names fuel steps pending hits s caller m w dynamic)
    (sourcePair : HeapPairing ⟨src,st.data.next⟩ st.data sigma)
    (cut : ∀ address, sigma address<mark ↔ address<mark)
    (order : mark≤st.data.next) (closed : OldClosed src mark)
    (source : HeapCollectCost mark src st.data.next pointer heap next root cost)
    (encoded : Encodable (mapPtr sigma pointer))
    (peak : st.data.next+(next-mark)≤ceiling.heap)
    (b : HostBindings) (address : Nat) (binding : profile.runtime.inst.funcs[16]?=some address)
    (closure : profile.runtime.funcs[address]?=some
      (.funcNative profile.runtime.inst (.tf [.i32,.i32] [.i32]) [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body)) :
    ∃ tau targetHeap actions s' m' w',
      BrowserRun b actions
        ⟨s,caller,[const32 (BitVec.ofNat 32 mark),const32 (runtimeWord (mapPtr sigma pointer)),.basic (.call 16)],w⟩
        ⟨s',caller,[const32 (runtimeWord (mapPtr tau root))],w'⟩ ∧
      RawRecordEvaluationState env bounds (AssemblyLisp.collect st targetHeap next) names
        (fuel-cost) (steps+BitVec.ofNat 32 cost) pending hits s' m' dynamic ∧
      HeapPairing ⟨heap,next⟩ ⟨targetHeap,next⟩ tau ∧ SavedPairMap mark sigma tau ∧ Encodable (mapPtr tau root) ∧
      next≤ceiling.heap ∧ names.finish≤ceiling.atoms ∧
      lengthMem m≤lengthMem m' ∧ EvaluationEffects w w' [] ∧ ScanInput w' st.world.keys := by
  have fresh:=heap_pairing_source_fresh sourcePair (raw_state_heap_fresh inputs.state)
  obtain ⟨sourceFuel,result,tau,copied,paired,rootEq,costEq,saved⟩:=
    paired_heap_collect_native_saved sourcePair cut order closed fresh source
  have capacity : result.next≤ceiling.heap := by
    rw [paired_collection_peak copied paired]
    exact peak
  obtain ⟨actions,s',m',w',run,state,rootValid,growth,effects,input⟩:=
    raw_precise_finite_collect_simulation profile maximum inputs copied costEq encoded order capacity b address binding closure
  have frontier : next=mark+(result.next-st.data.next) := paired.nextEq
  rw [←frontier] at state paired
  rw [←rootEq] at run rootValid
  have finalBound : next≤ceiling.heap := by
    have lower:=(raw_copy_source_ticks copied).1
    omega
  exact ⟨tau,_,actions,s',m',w',run,state,paired,saved,rootValid,finalBound,inputs.atomBound,growth,effects,input⟩


end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.raw_precise_paired_collect_saved
