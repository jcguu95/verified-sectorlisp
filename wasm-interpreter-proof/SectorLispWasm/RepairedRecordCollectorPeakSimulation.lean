import SectorLispWasm.RepairedEvaluatorRuntime
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedRecordCollectorInitial
import SectorLispWasm.CollectSourcePeakBudget

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- A given original car-first SOURCE collection/cost determines exact native16
fuel, root and heap. Every actual copier/move/caller run is constructed from the
SAME common evaluator input. Source ordering and the exact peak capacity remain separate duties;
neither conservative full-tree capacity/fuel nor a future collector state is assumed. -/
theorem record_collect_source_peak_simulation {env : EvaluatorRuntime} {bounds : ScanBounds}
    (profile : EvaluatorCopyProfile env) (maximum : profile.runtime.maxPages=bounds.maxPages)
    {st : AssemblyLisp.EvalState} {fuel mark gcCost next : Nat} {p root : Ptr} {out : Heap}
    {names : SourceNames} {ceiling : EvaluationCeiling} {steps pending hits : I32} {s : StoreRecord} {m : Memory}
    {caller : Frame} {w : HostWorld} {dynamic : List (Nat × List X86.Byte)}
    (inputs : RecordEvaluationInputs env bounds st [] gcCost ceiling names fuel steps pending hits s caller m w dynamic)
    (source : AssemblyLisp.CarFirstHeapCollect mark st.data.heap st.data.next p out next root)
    (costSpec : HeapCollectCost mark st.data.heap st.data.next p out next root gcCost)
    (ordered : HeapOrdered st.data.heap) (order : mark≤st.data.next) (encoded : Encodable p)
    {v : Value} (represented : Represents st.data.heap p v)
    (capacity : st.data.next+(next-mark)≤ceiling.heap)
    (b : HostBindings) (address : Nat) (binding : profile.runtime.inst.funcs[16]?=some address)
    (closure : profile.runtime.funcs[address]?=some
      (.funcNative profile.runtime.inst (.tf [.i32,.i32] [.i32]) [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body)) :
    ∃ actions s' m' w',
      BrowserRun b actions ⟨s,caller,[const32 (BitVec.ofNat 32 mark),const32 (runtimeWord p),.basic (.call 16)],w⟩
        ⟨s',caller,[const32 (runtimeWord root)],w'⟩ ∧
      RecordEvaluationState env bounds (AssemblyLisp.collect st out next) names (fuel-gcCost)
        (steps+BitVec.ofNat 32 gcCost) pending hits s' m' dynamic ∧ Encodable root ∧
      lengthMem m≤lengthMem m' ∧ EvaluationEffects w w' [] ∧ ScanInput w' st.world.keys := by
  obtain ⟨tree,expected,treeRep,sourceCopy,heapEq,nextEq,rootEq⟩:=AssemblyLisp.car_first_heap_collect_result source
  have treeEq : tree=v := represents_unique treeRep represented
  subst tree
  have initial:=inputs.collectorInitial profile maximum order
  have validSource:=AssocMemory.copySourceValid inputs.state.memory.toAssocMemory ordered
  have valid:=AssocMemory.representedCopyPtr inputs.state.memory.toAssocMemory represented encoded
  obtain ⟨sourceLower,sourceUpper,sourceFresh⟩:=source_copy_bounds st.data.heap st.data.heap mark
    st.data.next (v.depth+1) p v expected represented initial.fresh order (by omega) sourceCopy
  have peak : st.data.next+(next-mark)=expected.next := by rw [nextEq]; omega
  have space : expected.next≤profile.runtime.limit := by
    rw [profile.limitEq]
    exact Nat.le_trans (by rwa [peak] at capacity) inputs.heapSpace
  have costTicks:=heap_collect_cost_ticks costSpec
  have budget : 1+3*(expected.next-st.data.next)≤fuel := by
    have enough:=inputs.enough
    rw [nextEq] at costTicks
    omega
  have same : caller.inst=profile.runtime.inst := inputs.instanceEq.trans profile.instanceEq.symm
  obtain ⟨r,used,s',m',w',actions,copied,run,post,usedLower,usedUpper,lower,upper,ticks,globals,growth,bytes,effects⟩:=
    collect_source_peak_budget represented validSource valid fuel steps s m initial (v.depth+1) (by omega)
      expected sourceCopy budget space b caller same w address binding closure
  have sameCopy : expected=r := Option.some.inj (sourceCopy.symm.trans copied)
  subst expected
  have sameCost : used=gcCost := by rw [nextEq] at costTicks; omega
  rw [sameCost] at post
  obtain ⟨state,rootValid⟩:=inputs.state.afterCollectorCopy profile maximum copied validSource valid order
    space post globals growth bytes
  rw [←heapEq,←nextEq] at state
  rw [←rootEq] at rootValid run
  exact ⟨actions,s',m',w',run,state,rootValid,growth,effects,effects.remainingInput inputs.input (by simp)⟩

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.record_collect_source_peak_simulation
