import SectorLispWasm.RepairedParseBoundary
import SectorLispWasm.RepairedRawEvaluationState

namespace SectorLisp.WasmBridge.RepairedReader.ParseBoundary
open Wasm SlispCompiler.Wasm

/-- The actual cache/pending reset and optional input replacement preserve the
record-derived field representation. No old protected-atom invariant is used. -/
theorem raw_record_state {env : EvaluatorRuntime} {bounds : ScanBounds}
    {st : AssemblyLisp.EvalState} {names : SourceNames} {fuel : Nat} {steps pending hits : I32}
    {s : StoreRecord} {m : Memory} {dynamic : List (Nat × List X86.Byte)}
    (state : RawRecordEvaluationState env bounds st names fuel steps pending hits s m dynamic)
    (input : Option (List X86.BiosKey)) :
    RawRecordEvaluationState env bounds (source st input) names fuel steps 0 hits
      (store env s (BitVec.ofNat 32 st.cache.toNat) pending) m dynamic := by
  refine ⟨?_,⟨state.memory.toAssocMemory,state.memory.atomMemory,state.memory.atoms⟩,
    state.nameMemory,state.pages,state.records,state.fields⟩
  change EvaluatorState env st.data.next fuel names.finish steps 0 0
    (BitVec.ofNat 32 bounds.scratch) hits (store env s (BitVec.ofNat 32 st.cache.toNat) pending) m
  exact (cache_state state.runtime).afterPendingReset (raw:=0)

end SectorLisp.WasmBridge.RepairedReader.ParseBoundary
#print axioms SectorLisp.WasmBridge.RepairedReader.ParseBoundary.raw_record_state
