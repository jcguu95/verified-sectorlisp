import SectorLispWasm.RepairedRawCollectorInitial
import SectorLispWasm.RepairedExactEvaluationPrefix
import SectorLispWasm.RepairedExactEvaluationInputs
import SectorLispWasm.RepairedRawEvaluationSimulation
import SectorLispWasm.RepairedCollectorInitial

namespace SectorLisp.WasmBridge.RepairedReader
open RepairedReader Wasm SlispCompiler.Wasm

theorem RawRecordExactEvaluationInputs.collectorInitial {env : EvaluatorRuntime} {bounds : ScanBounds}
    (profile : EvaluatorCopyProfile env) (maximum : profile.runtime.maxPages=bounds.maxPages)
    {st : AssemblyLisp.EvalState} {events : List X86.BiosEvent} {cost fuel mark : Nat}
    {names : SourceNames} {ceiling : EvaluationCeiling} {steps pending hits : I32} {s : StoreRecord} {m : Memory}
    {caller : Frame} {w : HostWorld} {dynamic : List (Nat × List X86.Byte)}
    (inputs : RawRecordExactEvaluationInputs env bounds st events cost ceiling names fuel steps pending hits s caller m w dynamic)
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

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.RawRecordExactEvaluationInputs.collectorInitial
