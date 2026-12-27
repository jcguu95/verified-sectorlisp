import SectorLispWasm.RepairedExactEvaluationInputs
import SectorLispWasm.RepairedPairedBaseCases
import SectorLispWasm.RepairedRawEvaluationBase

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm

/-- Actual native22 NIL uses exactly one tick with arbitrary remaining input.
No child IH, extra input-fuel reserve or future machine run is required. -/
theorem paired_precise_eval_nil (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (names : SourceNames) (st : AssemblyLisp.EvalState) (environment : Ptr) (ceiling : EvaluationCeiling) :
    PairedPreciseEvaluationSimulation env bounds b st st names names (.atom 0) [] 1 ceiling
      (fun sigma => RepairedReader.evaluationCall 22 (.atom 0) (mapPtr sigma environment)) := by
  intro actual sigma fuel steps pending hits s m caller w dynamic paired inputs
  obtain ⟨actions,run,state,effects⟩:=raw_nil_correct env bounds actual names fuel steps pending hits s m caller b w dynamic
    (mapPtr sigma environment) inputs.state (by have enough:=inputs.enough;omega) inputs.instanceEq
    22 env.evalAddress [.i32] 0 EvalBody.evalRest env.evalBinding env.evalClosure
  exact PairedEvaluationResult.same_map paired
    ⟨actions,_,m,hitWorld w 0,pending,hits,dynamic,run,state,inputs.heapBound,inputs.atomBound,
      by change 0<32768;decide,Nat.le_refl _,effects,effects.remainingInput inputs.input (by simp)⟩

/-- Exact-cost QUOTE transports both original fetches and returns complete
paired state. Input may remain; the actual dynamic hit/global11 write are kept. -/
theorem paired_precise_eval_quote (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (names : SourceNames) (effects : AssemblyLisp.PrimitiveEffects) (st : AssemblyLisp.EvalState)
    (address : Nat) (environment arguments value tail : Ptr) (ceiling : EvaluationCeiling)
    (found : AssemblyLisp.fetch st (.cell address)=some (.atom 12,arguments))
    (valueFound : AssemblyLisp.fetch st arguments=some (value,tail)) :
    PairedPreciseEvaluationSimulation env bounds b st st names names value [] 1 ceiling
      (fun sigma => RepairedReader.evaluationCall 22 (mapPtr sigma (.cell address)) (mapPtr sigma environment)) := by
  intro actual sigma fuel steps pending hits s m caller w dynamic paired inputs
  have node:=paired_original_fetch paired.heap paired.included paired.atoms inputs.state found
  have selected:=paired_original_fetch paired.heap paired.included paired.atoms inputs.state valueFound
  obtain ⟨actions,s',run,state,encoded,effects⟩:=raw_quote_correct env bounds effects actual names fuel steps pending hits
    s m caller b w dynamic (sigma address) (mapPtr sigma environment) (mapPtr sigma arguments) (mapPtr sigma value)
    (mapPtr sigma tail) inputs.state (by have enough:=inputs.enough;omega) inputs.instanceEq node selected
  exact PairedEvaluationResult.same_map paired
    ⟨actions,s',m,hitWorld w 2,pending,hits+1,dynamic,run,state,inputs.heapBound,inputs.atomBound,encoded,
      Nat.le_refl _,effects,effects.remainingInput inputs.input (by simp)⟩

/-- A finite original symbol lookup uses its exact source cost, not an extra
queue reserve, and retains the same full paired result with arbitrary input. -/
theorem paired_precise_eval_symbol (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (names : SourceNames) (st : AssemblyLisp.EvalState) (symbol : Nat) (environment result : Ptr)
    (cost : Nat) (ceiling : EvaluationCeiling) (different : symbol≠0)
    (source : AssocCost st.data.heap (.atom symbol) environment result cost) (encoded : Encodable (.atom symbol)) :
    PairedPreciseEvaluationSimulation env bounds b st st names names result [] (1+cost) ceiling
      (fun sigma => RepairedReader.evaluationCall 22 (.atom symbol) (mapPtr sigma environment)) := by
  intro actual sigma fuel steps pending hits s m caller w dynamic paired inputs
  have lookup:=heap_pairing_assoc paired.heap source
  obtain ⟨actions,s',w',run,state,resultEncoded,effects⟩:=raw_symbol_correct env bounds actual names fuel steps pending hits
    s m caller b w dynamic symbol (mapPtr sigma environment) (mapPtr sigma result) cost inputs.state different
    (by simpa only [mapPtr] using lookup) encoded inputs.enough inputs.instanceEq
  exact PairedEvaluationResult.same_map paired
    ⟨actions,s',m,w',pending,hits,dynamic,run,state,inputs.heapBound,inputs.atomBound,resultEncoded,
      Nat.le_refl _,effects,effects.remainingInput inputs.input (by simp)⟩

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_eval_nil
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_eval_quote
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_eval_symbol
