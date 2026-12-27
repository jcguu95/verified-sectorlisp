import SectorLispWasm.RepairedRecordEvaluationState
import SectorLispWasm.RepairedRawEvaluationState

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- Derive the decoder-admitted raw view of the same actual initialized memory.
    The physical heap, records, globals and counters are unchanged; only the
    source field map is refreshed. No new machine state is assumed. -/
theorem RecordEvaluationState.toRaw {env : EvaluatorRuntime} {bounds : ScanBounds}
    {st : AssemblyLisp.EvalState} {names : SourceNames} {fuel : Nat}
    {steps pending hits : I32} {s : StoreRecord} {m : Memory}
    {dynamic : List (Nat × List X86.Byte)}
    (state : RecordEvaluationState env bounds st names fuel steps pending hits s m dynamic) :
    RawRecordEvaluationState env bounds {st with atomicFields:=rawFields (recordByte names.records)}
      names fuel steps pending hits s m dynamic := by
  let reader : AssemblyReader.ReaderState := ⟨st,names.records,names.finish,0⟩
  have memory : ReaderMemory env.toReadRuntime reader dynamic m := ⟨state.records,state.nameMemory⟩
  exact ⟨state.runtime,memory.raw_eval_memory state.memory.toAssocMemory,
    state.nameMemory,state.pages,state.records,rfl⟩

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.RecordEvaluationState.toRaw
