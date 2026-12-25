import SectorLispWasm.RepairedEvaluatorRuntime
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedNamedUniformPrimitives
import SectorLispWasm.RepairedEvalQuoteCorrect

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- The common full-state contract is discharged for actual native NIL calls.
No recursive induction hypothesis or machine-run premise is required. -/
theorem named_evaluation_nil_simulation (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings) (boundary : SourceNames)
    (st : AssemblyLisp.EvalState) (environment : Ptr) (ceiling : EvaluationCeiling)
    (index address : Nat) (locals : List ValueType) (rule : I32) (rest : Wasm.Expr)
    (binding : env.inst.funcs[index]?=some address)
    (closure : env.funcs[address]?=some (.funcNative env.inst (.tf [.i32,.i32] [.i32]) locals
      ([.call 6]++EvalBody.nilCheck rule++rest))) :
    NamedEvaluationSimulation env bounds b st st boundary boundary (.atom 0) [] 1 ceiling (evaluationCall index (.atom 0) environment) := by
  intro fuel steps pending hits s m caller w dynamic inputs named
  have positive : 0<fuel := by have enough:=inputs.enough; omega
  obtain ⟨actions,run,returned⟩:=eval_nil_call env.toReadRuntime b s caller m w st.data.next fuel boundary.finish steps
    (BitVec.ofNat 32 st.cache.toNat) pending (BitVec.ofNat 32 bounds.scratch) environment index address locals rule rest
    inputs.state.runtime.toReadRuntimeState positive inputs.instanceEq binding closure
  have state : EvaluationState env bounds st (fuel-1) boundary.finish (steps+1) pending hits
      (scanTickStore env.toScanRuntime s fuel steps) m dynamic :=
    ⟨inputs.state.runtime.afterTick positive,inputs.state.memory,inputs.state.names,inputs.state.pages,inputs.state.protectedAtoms⟩
  have effects:=EvaluationEffects.hit w rule
  exact ⟨actions,_,m,hitWorld w rule,pending,hits,dynamic,run,⟨state,named.records⟩,inputs.heapBound,inputs.atomBound,
    by change 0<32768; decide,Nat.le_refl _,effects,effects.remainingInput inputs.input (by simp)⟩

/-- Original Eval NIL with the common full result/resources and actual call22. -/
theorem named_evaluation_eval_nil (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings) (boundary : SourceNames)
    (st : AssemblyLisp.EvalState) (environment : Ptr) (ceiling : EvaluationCeiling) :
    NamedEvaluationSimulation env bounds b st st boundary boundary (.atom 0) [] 1 ceiling (evaluationCall 22 (.atom 0) environment) :=
  named_evaluation_nil_simulation env bounds b boundary st environment ceiling 22 env.evalAddress [.i32] 0
    EvalBody.evalRest env.evalBinding env.evalClosure

/-- Original Evlis NIL with the SAME full result/resources and actual call17. -/
theorem named_evaluation_evlis_nil (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings) (boundary : SourceNames)
    (st : AssemblyLisp.EvalState) (environment : Ptr) (ceiling : EvaluationCeiling) :
    NamedEvaluationSimulation env bounds b st st boundary boundary (.atom 0) [] 1 ceiling (evaluationCall 17 (.atom 0) environment) :=
  named_evaluation_nil_simulation env bounds b boundary st environment ceiling 17 env.evlisAddress [.i32,.i32,.i32,.i32] 5
    EvalBody.evlisRest env.evlisBinding env.evlisClosure

/-- Every finite successful source symbol lookup supplies all native22/Assoc13
children and the common FULL result. No child simulation hypothesis remains. -/
theorem named_evaluation_symbol_simulation (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings) (boundary : SourceNames)
    (st : AssemblyLisp.EvalState) (symbol : Nat) (environment result : Ptr) (cost : Nat)
    (ceiling : EvaluationCeiling) (different : symbol≠0)
    (source : AssocCost st.data.heap (.atom symbol) environment result cost) (encoded : Encodable (.atom symbol)) :
    NamedEvaluationSimulation env bounds b st st boundary boundary result [] (1+cost) ceiling (evaluationCall 22 (.atom symbol) environment) := by
  intro fuel steps pending hits s m caller w dynamic inputs named
  obtain ⟨actions,s',w',run,returned,actual,sameMemory,frame⟩:=
    (eval_symbol_cost_simulation env.toAssocRuntime different source) st.data.next fuel boundary.finish steps
      (BitVec.ofNat 32 st.cache.toNat) pending (BitVec.ofNat 32 bounds.scratch) s m caller b w
      inputs.state.runtime.toReadRuntimeState inputs.state.memory.toAssocMemory encoded
      (by have enough:=inputs.enough; omega) inputs.instanceEq
  have state : EvaluationState env bounds st (fuel-(1+cost)) boundary.finish (steps+BitVec.ofNat 32 (1+cost))
      pending hits s' m dynamic :=
    ⟨inputs.state.runtime.afterAssoc returned frame,inputs.state.memory,inputs.state.names,inputs.state.pages,inputs.state.protectedAtoms⟩
  have effects:=EvaluationEffects.ofScan actual
  exact ⟨actions,s',m,w',pending,hits,dynamic,run,⟨state,named.records⟩,inputs.heapBound,inputs.atomBound,
    AssocMemory.resultEncoded inputs.state.memory.toAssocMemory (assoc_cost_erases source),Nat.le_refl _,effects,
    effects.remainingInput inputs.input (by simp)⟩

/-- Complete original QUOTE has the common full result and its real dynamic-hit
increment. All native22/21/field/decode children are constructed; no IH remains. -/
theorem named_evaluation_quote_simulation (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings) (boundary : SourceNames)
    (effects : AssemblyLisp.PrimitiveEffects) (st : AssemblyLisp.EvalState) (address : Nat)
    (environment arguments value tail : Ptr) (ceiling : EvaluationCeiling)
    (found : AssemblyLisp.fetch st (.cell address)=some (.atom 12,arguments))
    (valueFound : AssemblyLisp.fetch st arguments=some (value,tail)) :
    NamedEvaluationSimulation env bounds b st st boundary boundary value [] 1 ceiling (evaluationCall 22 (.cell address) environment) := by
  intro fuel steps pending hits s m caller w dynamic inputs named
  obtain ⟨_,actions,run,returned,actual⟩:=eval_quote_correct env effects st fuel boundary.finish steps
    (BitVec.ofNat 32 st.cache.toNat) pending (BitVec.ofNat 32 bounds.scratch) hits s m caller b w
    address environment arguments value tail inputs.state.runtime inputs.state.memory
    (by have enough:=inputs.enough; omega) inputs.instanceEq found valueFound
  have state : EvaluationState env bounds st (fuel-1) boundary.finish (steps+1) pending (hits+1) _ m dynamic :=
    ⟨returned,inputs.state.memory,inputs.state.names,inputs.state.pages,inputs.state.protectedAtoms⟩
  have observations:=EvaluationEffects.ofScan actual
  exact ⟨actions,_,m,hitWorld w 2,pending,hits+1,dynamic,run,⟨state,named.records⟩,inputs.heapBound,inputs.atomBound,
    (inputs.state.memory.fetch_encoded valueFound).2.1,Nat.le_refl _,observations,
    observations.remainingInput inputs.input (by simp)⟩

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.named_evaluation_nil_simulation
#print axioms SectorLisp.WasmBridge.RepairedReader.named_evaluation_eval_nil
#print axioms SectorLisp.WasmBridge.RepairedReader.named_evaluation_evlis_nil
#print axioms SectorLisp.WasmBridge.RepairedReader.named_evaluation_symbol_simulation
#print axioms SectorLisp.WasmBridge.RepairedReader.named_evaluation_quote_simulation
