import SectorLispWasm.RepairedReadSourceResources
import SectorLispWasm.RepairedReadPreciseValueResetCorrect
import SectorLispWasm.RepairedEvaluatorRuntime
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.ReadSourceInvariant
import SectorLispWasm.RepairedReadValueResetCorrect

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- Final SOURCE heap capacity and the physical heap/scratch layout derive all pointer widths. -/
theorem PreciseReaderInputs.cellEncoding {env : ReadRuntime} {bounds : ScanBounds}
    {st out : AssemblyReader.ReaderState} {cost : Nat} {s : StoreRecord} {caller : Frame}
    {m : Memory} {w : HostWorld} {fuel : Nat} {steps : I32} {dynamic : List (Nat × List X86.Byte)}
    (inputs : PreciseReaderInputs env bounds st out cost s caller m w fuel steps dynamic) :
    ∀ index, index<out.eval.data.next → Encodable (.cell index) := by
  intro index before
  have heap:=inputs.heapSpace
  have layout:=inputs.limits.heapLayout
  have address:=bounds.addressBound
  unfold cellAddress at layout
  change 32768+4*index<4294967296; omega

/-- Source invariant, result encoding and unchanged atomic-field map are derived from
original finite READ and existing entry resources, without any future representation premise. -/
theorem PreciseReaderInputs.resetSourceResult {env : ReadRuntime} {bounds : ScanBounds}
    {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    {s : StoreRecord} {caller : Frame} {m : Memory} {w : HostWorld} {fuel : Nat} {steps : I32}
    {dynamic : List (Nat × List X86.Byte)}
    (inputs : PreciseReaderInputs env bounds st out cost s caller m w fuel steps dynamic)
    (memory : EvalMemory st.eval m)
    (source : ReadCost browserReaderContext (readRawState st) out value events cost) :
    ReaderSourceResult (readRawState st) out value := by
  exact read_cost_source_invariant browserReaderContext source
    (inputs.representation.sourceInvariant memory).raw
    (Nat.le_trans inputs.atomSpace inputs.limits.atomLimit) inputs.cellEncoding

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.PreciseReaderInputs.cellEncoding
#print axioms SectorLisp.WasmBridge.RepairedReader.PreciseReaderInputs.resetSourceResult
