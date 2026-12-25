import SectorLispWasm.RepairedRecordEvaluationState
import SectorLispWasm.RepairedInitializedEvaluator

namespace SectorLisp.WasmBridge.RepairedReader.InitializedEvaluator
open Wasm SlispCompiler.Wasm

/-- The existing initialized source heap/world/cache, with atom fields read
from the complete initialized original record bytes and zero suffix. -/
def recordInitialState (world : X86.BiosWorld) : AssemblyLisp.EvalState :=
  (AssemblyReader.refreshFields (InitialSource.reader world)).eval

/-- Actual shipped initialized globals, memory and closures establish the
corrected common state; no initialized primitive execution is a premise.
This proves the atom-valued record field representation, not the remaining
raw cell/invalid-field or complete interpreter behavior. -/
theorem record_initial_state (options : Options) (maxToken : Nat) (fits : maxToken<32768)
    (world : X86.BiosWorld) :
    RecordEvaluationState (Profiles.evaluator options).toEvaluatorRuntime (bounds options maxToken fits)
      (recordInitialState world) (initialNames world) options.fuel 0 0 0
      (BrowserWarmup.restored options) InitialData.memory [] := by
  have reader : ReaderMemory (Profiles.evaluator options).toEvaluatorRuntime.toReadRuntime
      (InitialSource.reader world) [] InitialData.memory := by
    refine ⟨?_,initial_memory options⟩
    simp only [InitialSource.reader,List.append_nil]
  refine ⟨Profiles.evaluator_state options,?_,initial_memory options,?_,?_,rfl⟩
  · exact reader.refreshed_eval_memory (InitialSource.eval_memory world).toAssocMemory
  · refine ⟨by rfl,⟨1,?_,by change 1≤2048;decide⟩,by change decide ((2048:Nat)≤2048)=true;rfl⟩
    rw [InitialData.memory_length];rfl
  · simp only [initialNames,SourceNames.ofReader,InitialSource.reader,List.append_nil]

end SectorLisp.WasmBridge.RepairedReader.InitializedEvaluator
#print axioms SectorLisp.WasmBridge.RepairedReader.InitializedEvaluator.record_initial_state
