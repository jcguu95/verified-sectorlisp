import SectorLispWasm.RepairedRawEvaluationHit
import SectorLispWasm.RepairedExactEvaluationPrefix
import SectorLispWasm.RepairedRawEvaluationResources

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

theorem RawRecordExactEvaluationInputs.afterHit {env : EvaluatorRuntime} {bounds : ScanBounds}
    {st : AssemblyLisp.EvalState} {events : List X86.BiosEvent} {cost fuel : Nat}
    {names : SourceNames} {ceiling : EvaluationCeiling} {steps pending hits : I32} {s : StoreRecord} {caller : Frame}
    {m : Memory} {w : HostWorld} {dynamic : List (Nat × List X86.Byte)}
    (inputs : RawRecordExactEvaluationInputs env bounds st events cost ceiling names fuel steps pending hits s caller m w dynamic)
    (index : Nat) :
    RawRecordExactEvaluationInputs env bounds st events cost ceiling names fuel steps pending hits s caller m (hitWorld w index) dynamic := by
  have state : RawRecordEvaluationState env bounds st names (fuel-0) (steps+BitVec.ofNat 32 0)
      pending hits s m dynamic := by simpa using inputs.state
  simpa using inputs.afterSilent state (EvaluationEffects.hit w index) (used:=0) (childCost:=cost)
    (by omega) inputs.instanceEq

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.RawRecordExactEvaluationInputs.afterHit
