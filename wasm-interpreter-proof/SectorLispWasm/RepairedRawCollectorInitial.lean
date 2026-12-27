import SectorLispWasm.RepairedRawEvaluationSimulation
import SectorLispWasm.RepairedCollectorInitial

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

theorem RawRecordEvaluationInputs.collectorInitial {env : EvaluatorRuntime} {bounds : ScanBounds}
    (profile : EvaluatorCopyProfile env) (maximum : profile.runtime.maxPages=bounds.maxPages)
    {st : AssemblyLisp.EvalState} {events : List X86.BiosEvent} {cost fuel mark : Nat}
    {names : SourceNames} {ceiling : EvaluationCeiling} {steps pending hits : I32} {s : StoreRecord} {m : Memory}
    {caller : Frame} {w : HostWorld} {dynamic : List (Nat × List X86.Byte)}
    (inputs : RawRecordEvaluationInputs env bounds st events cost ceiling names fuel steps pending hits s caller m w dynamic)
    (order : mark≤st.data.next) :
    CopyRuntimeState profile.runtime st.data.heap st.data.heap mark st.data.next st.data.next fuel steps s m := by
  have limit : st.data.next≤profile.runtime.limit := by
    rw [profile.limitEq]; exact Nat.le_trans inputs.heapBound inputs.heapSpace
  refine ⟨?_,?_,?_,?_,?_,inputs.state.runtime.fuelFits,limit,inputs.state.runtime.memory,
    inputs.state.pages.address,?_,?_,?_,staging_heap_initial _ _ _ _ _ inputs.state.memory.stored,
    AssocMemory.fresh inputs.state.memory.toAssocMemory,order,Nat.le_refl _⟩
  · rw [profile.funcsEq]; exact inputs.state.runtime.funcs
  · simpa only [profile.countEq] using inputs.state.runtime.countLookup
  · simpa only [profile.fuelEq] using inputs.state.runtime.fuelLookup
  · simpa only [profile.stepsEq] using inputs.state.runtime.stepsLookup
  · simpa only [profile.limitGlobalEq] using inputs.state.runtime.heapLimitLookup
  · simpa only [maximum] using inputs.state.pages.pages
  · simpa only [maximum] using inputs.state.pages.maximum
  · exact EvalMemory.heap_frontier inputs.state.memory

/-- SOURCE copy pointer bounds and the ACTUAL post-state restore the complete
common RawRecordEvaluationState, including encoded cells, raw field loads, ordered names,
globals, pages and protected atoms. No full successor memory/state is an input. -/
theorem RawRecordEvaluationState.afterCollectorCopy {env : EvaluatorRuntime} {bounds : ScanBounds}
    (profile : EvaluatorCopyProfile env) (maximum : profile.runtime.maxPages=bounds.maxPages)
    {st : AssemblyLisp.EvalState} {fuel mark sourceFuel used : Nat} {p : Ptr} {r : CopyResult}
    {names : SourceNames} {steps pending hits : I32} {s s' : StoreRecord} {m m' : Memory} {dynamic : List (Nat × List X86.Byte)}
    (initial : RawRecordEvaluationState env bounds st names fuel steps pending hits s m dynamic)
    (source : copy st.data.heap mark sourceFuel st.data.heap st.data.next p=some r)
    (validSource : CopySourceValid st.data.heap st.data.next) (valid : CopyPtrValid st.data.next p)
    (order : mark≤st.data.next) (space : r.next≤profile.runtime.limit)
    (post : CollectedState profile.runtime (C.compactHeap r.heap mark st.data.next (r.next-st.data.next))
      (mark+(r.next-st.data.next)) (fuel-used) (steps+BitVec.ofNat 32 used) s' m')
    (globals : PairlisStoreFrame s s') (growth : lengthMem m≤lengthMem m')
    (bytes : ScanPreserves m m' 65536) :
    RawRecordEvaluationState env bounds
      (AssemblyLisp.collect st (C.compactHeap r.heap mark st.data.next (r.next-st.data.next)) (mark+(r.next-st.data.next)))
      names (fuel-used) (steps+BitVec.ofNat 32 used) pending hits s' m' dynamic ∧
    Encodable (mapPtr (C.renumber mark st.data.next) r.root) := by
  have initialChildren : HeapPointerBounds st.data.heap st.data.next :=
    fun index u v found => (validSource index u v found).2
  obtain ⟨_,children,rootValid⟩:=logical_gc_pointer_bounds (copy_logical_car_first source)
    validSource order (Nat.le_refl _) initialChildren valid
  have represented:=post.toAssocMemory (compact_heap_encoded children order space)
  have atomMap : (AssemblyLisp.collect st (C.compactHeap r.heap mark st.data.next (r.next-st.data.next))
      (mark+(r.next-st.data.next))).atomicFields=st.atomicFields := rfl
  refine ⟨⟨initial.runtime.afterCollector profile post globals,
    initial.memory.afterCollector represented atomMap bytes growth,?_,ScanMemory.afterCollector post maximum,initial.records,initial.fields⟩,
    renamed_pointer_encoded order rootValid space⟩
  exact initial.nameMemory.afterCollector bytes growth post.stored post.covers (by have finishBound:=initial.runtime.finishBound; omega)

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.RawRecordEvaluationInputs.collectorInitial
#print axioms SectorLisp.WasmBridge.RepairedReader.RawRecordEvaluationState.afterCollectorCopy
