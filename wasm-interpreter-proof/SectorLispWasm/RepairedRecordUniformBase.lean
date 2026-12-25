import SectorLispWasm.RepairedRecordEvaluationSimulation
import SectorLispWasm.RepairedRecordEvaluationBase

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- Actual NIL call returns the full common recursive contract, including
record coherence and remaining input. No child-run hypothesis is required. -/
theorem record_uniform_nil (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (names : SourceNames) (st : AssemblyLisp.EvalState) (environment : Ptr) (ceiling : EvaluationCeiling)
    (index address : Nat) (locals : List ValueType) (rule : I32) (rest : Wasm.Expr)
    (binding : env.inst.funcs[index]?=some address)
    (closure : env.funcs[address]?=some (.funcNative env.inst (.tf [.i32,.i32] [.i32]) locals
      ([.call 6]++EvalBody.nilCheck rule++rest))) :
    RecordEvaluationSimulation env bounds b st st names names (.atom 0) [] 1 ceiling
      (evaluationCall index (.atom 0) environment) := by
  intro fuel steps pending hits s m caller w dynamic inputs
  have positive : 0<fuel := by have enough:=inputs.enough;omega
  obtain ⟨actions,run,state,effects⟩:=record_nil_correct env bounds st names fuel steps pending hits s m caller b w
    dynamic environment inputs.state positive inputs.instanceEq index address locals rule rest binding closure
  exact ⟨actions,_,m,hitWorld w rule,pending,hits,dynamic,run,state,inputs.heapBound,inputs.atomBound,
    by change 0<32768;decide,Nat.le_refl _,effects,effects.remainingInput inputs.input (by simp)⟩

theorem record_uniform_eval_nil (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (names : SourceNames) (st : AssemblyLisp.EvalState) (environment : Ptr) (ceiling : EvaluationCeiling) :
    RecordEvaluationSimulation env bounds b st st names names (.atom 0) [] 1 ceiling
      (evaluationCall 22 (.atom 0) environment) :=
  record_uniform_nil env bounds b names st environment ceiling 22 env.evalAddress [.i32] 0
    EvalBody.evalRest env.evalBinding env.evalClosure

theorem record_uniform_evlis_nil (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (names : SourceNames) (st : AssemblyLisp.EvalState) (environment : Ptr) (ceiling : EvaluationCeiling) :
    RecordEvaluationSimulation env bounds b st st names names (.atom 0) [] 1 ceiling
      (evaluationCall 17 (.atom 0) environment) :=
  record_uniform_nil env bounds b names st environment ceiling 17 env.evlisAddress [.i32,.i32,.i32,.i32] 5
    EvalBody.evlisRest env.evlisBinding env.evlisClosure

/-- Finite successful symbol lookup constructs actual native calls and the
same full recursive result for current record-derived fields. -/
theorem record_uniform_symbol (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (names : SourceNames) (st : AssemblyLisp.EvalState) (symbol : Nat) (environment result : Ptr)
    (cost : Nat) (ceiling : EvaluationCeiling) (different : symbol≠0)
    (source : AssocCost st.data.heap (.atom symbol) environment result cost) (encoded : Encodable (.atom symbol)) :
    RecordEvaluationSimulation env bounds b st st names names result [] (1+cost) ceiling
      (evaluationCall 22 (.atom symbol) environment) := by
  intro fuel steps pending hits s m caller w dynamic inputs
  obtain ⟨actions,s',w',run,state,resultEncoded,effects⟩:=record_symbol_correct env bounds st names fuel steps pending
    hits s m caller b w dynamic symbol environment result cost inputs.state different source encoded
    (by have enough:=inputs.enough;omega) inputs.instanceEq
  exact ⟨actions,s',m,w',pending,hits,dynamic,run,state,inputs.heapBound,inputs.atomBound,resultEncoded,
    Nat.le_refl _,effects,effects.remainingInput inputs.input (by simp)⟩

/-- Actual QUOTE returns its value, dynamic hit and full recursive state. -/
theorem record_uniform_quote (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (names : SourceNames) (effects : AssemblyLisp.PrimitiveEffects) (st : AssemblyLisp.EvalState)
    (address : Nat) (environment arguments value tail : Ptr) (ceiling : EvaluationCeiling)
    (found : AssemblyLisp.fetch st (.cell address)=some (.atom 12,arguments))
    (valueFound : AssemblyLisp.fetch st arguments=some (value,tail)) :
    RecordEvaluationSimulation env bounds b st st names names value [] 1 ceiling
      (evaluationCall 22 (.cell address) environment) := by
  intro fuel steps pending hits s m caller w dynamic inputs
  obtain ⟨actions,s',run,state,resultEncoded,actual⟩:=record_quote_correct env bounds effects st names fuel steps pending
    hits s m caller b w dynamic address environment arguments value tail inputs.state
    (by have enough:=inputs.enough;omega) inputs.instanceEq found valueFound
  exact ⟨actions,s',m,hitWorld w 2,pending,hits+1,dynamic,run,state,inputs.heapBound,inputs.atomBound,resultEncoded,
    Nat.le_refl _,actual,actual.remainingInput inputs.input (by simp)⟩

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.record_uniform_nil
#print axioms SectorLisp.WasmBridge.RepairedReader.record_uniform_eval_nil
#print axioms SectorLisp.WasmBridge.RepairedReader.record_uniform_evlis_nil
#print axioms SectorLisp.WasmBridge.RepairedReader.record_uniform_symbol
#print axioms SectorLisp.WasmBridge.RepairedReader.record_uniform_quote
