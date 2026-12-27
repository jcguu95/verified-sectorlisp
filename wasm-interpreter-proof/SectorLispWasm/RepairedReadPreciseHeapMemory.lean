import SectorLispWasm.RepairedReadHeapMemory
import SectorLispWasm.RepairedEvaluatorRuntime
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedReadPreciseSourceResources
import SectorLispWasm.RepairedEvaluatorReadState

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- Source induction and actual reader memory/growth derive every allocated-cell
fetch invariant. Final physical capacity follows from the preserved per-cell memory capacity,
source heap limit and physical layout; it is not an assumed successful successor. -/
theorem PreciseReaderInputs.afterReadHeap {env : ReadRuntime} {bounds : ScanBounds}
    {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    {s : StoreRecord} {caller : Frame} {m m' : Memory} {w : HostWorld} {fuel : Nat} {steps : I32}
    {dynamic dynamic' : List (Nat × List X86.Byte)}
    (inputs : PreciseReaderInputs env bounds st out cost s caller m w fuel steps dynamic)
    (memory : EvalMemory st.eval m)
    (source : ReadCost browserReaderContext (readRawState st) out value events cost)
    (names : ReaderMemory env out dynamic' m') (_growth : lengthMem m≤lengthMem m') :
    AssocMemory out.eval.data.heap out.eval.data.next m' ∧ Encodable value ∧
      out.eval.atomicFields=st.eval.atomicFields := by
  obtain ⟨invariant,encoded,atomic⟩:=inputs.resetSourceResult memory source
  refine ⟨⟨names.memory.heap,invariant.domain,inputs.cellEncoding,?_,?_,invariant.children⟩,encoded,atomic⟩
  · intro index before
    have heap:=inputs.heapSpace
    have layout:=inputs.limits.heapLayout
    have address:=bounds.addressBound
    unfold cellAddress at layout ⊢; omega
  · exact names.memory.heapCapacity

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.PreciseReaderInputs.afterReadHeap
