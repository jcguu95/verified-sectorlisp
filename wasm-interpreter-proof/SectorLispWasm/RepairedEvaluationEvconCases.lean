import SectorLispWasm.RepairedEvaluatorRuntime
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedEvaluationEvcon

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- Host hit bookkeeping has no source I/O, counter or memory effect. -/
theorem EvaluationInputs.afterHit {env : EvaluatorRuntime} {bounds : ScanBounds}
    {st : AssemblyLisp.EvalState} {events : List X86.BiosEvent} {cost fuel finish : Nat}
    {ceiling : EvaluationCeiling} {steps pending hits : I32} {s : StoreRecord} {caller : Frame}
    {m : Memory} {w : HostWorld} {dynamic : List (Nat × List X86.Byte)}
    (inputs : EvaluationInputs env bounds st events cost ceiling fuel finish steps pending hits s caller m w dynamic)
    (index : Nat) :
    EvaluationInputs env bounds st events cost ceiling fuel finish steps pending hits s caller m (hitWorld w index) dynamic := by
  have state : EvaluationState env bounds st (fuel-0) finish (steps+BitVec.ofNat 32 0)
      pending hits s m dynamic := by simpa using inputs.state
  simpa using inputs.afterSilent state (EvaluationEffects.hit w index) (used:=0) (childCost:=cost)
    (by omega) inputs.instanceEq

/-- Selected Evcon uses CURRENT body fetches after predicate evaluation, actual
hit7 and tail Eval22, and returns through the original native caller. Both uniform
IHs are the SAME complete evaluator contract and remain mutual-induction duties. -/
theorem evaluation_evcon_selected (env : CurrentEvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (effects : AssemblyLisp.PrimitiveEffects) (primitive : PrimitiveCostRelations)
    (spec : PrimitiveCostSpec effects primitive) (observations : PrimitiveSourceEffects effects)
    (st middle out : AssemblyLisp.EvalState)
    (clauses environment oldClause oldTail test payload predicate clause tail ignored bodyTail body bodyRest result : Ptr)
    (first second : List X86.BiosEvent) (predicateCost childCost : Nat) (ceiling : EvaluationCeiling)
    (node : AssemblyLisp.fetch st clauses=some (oldClause,oldTail))
    (found : AssemblyLisp.fetch st oldClause=some (test,payload))
    (predicateSource : EvalCost effects primitive st test environment middle predicate first predicateCost)
    (different : predicate≠.atom 0) (current : AssemblyLisp.fetch middle clauses=some (clause,tail))
    (clauseFound : AssemblyLisp.fetch middle clause=some (ignored,bodyTail))
    (bodyFound : AssemblyLisp.fetch middle bodyTail=some (body,bodyRest))
    (predicateIH : EvaluationSimulation env.toEvaluatorRuntime bounds b st middle predicate first predicateCost ceiling
      (evaluationCall 22 test environment))
    (bodyIH : EvaluationSimulation env.toEvaluatorRuntime bounds b middle out result second childCost ceiling
      (evaluationCall 22 body environment)) :
    EvaluationSimulation env.toEvaluatorRuntime bounds b st out result (first++second)
      (1+predicateCost+childCost) ceiling (evaluationCall 18 clauses environment) := by
  intro fuel finish steps pending hits s m caller w dynamic inputs
  let f:=evconRefetchFrame env.inst clauses environment clause test predicate tail
  obtain ⟨_,s',m',w',finish',pending',hits',dynamic',prefixRun,laterInputs,predEncoded,prefixGrowth,prefixEffects⟩:=
    evaluation_evcon_predicate env bounds b effects primitive spec observations st middle clauses environment
      oldClause oldTail test payload predicate clause tail first second predicateCost childCost ceiling
      node found predicateSource current predicateIH fuel finish steps pending hits s m caller w dynamic inputs
  have nonzero : runtimeWord predicate≠(0:I32) := by
    intro zero
    exact different (runtimeWord_injective predEncoded (by change 0<32768; decide) zero)
  have select:=evcon_predicate_nonzero s' f (runtimeWord predicate) (by simp [f,evconRefetchFrame]) nonzero
  obtain ⟨_,selectRun,_⟩:=browser_run_of_reduceTrans (reduceTrans_append select (toEList evconSelected)) b w'
  obtain ⟨_,bodyPrefix⟩:=evcon_selected_body_prefix env.toEvaluatorRuntime middle
    (fuel-(1+predicateCost)) finish' (steps+BitVec.ofNat 32 (1+predicateCost))
    (BitVec.ofNat 32 middle.cache.toNat) pending' (BitVec.ofNat 32 bounds.scratch) hits' s' m' b w'
    clauses environment clause test predicate tail ignored bodyTail body bodyRest
    laterInputs.state.runtime laterInputs.state.memory clauseFound bodyFound
  obtain ⟨_,sFinal,mFinal,wFinal,finishFinal,pendingFinal,hitsFinal,dynamicFinal,childRun,
      finalState,heapBound,atomBound,resultEncoded,childGrowth,childEffects,inputFinal⟩:=
    bodyIH (fuel-(1+predicateCost)) finish' (steps+BitVec.ofNat 32 (1+predicateCost)) pending' hits' s' m' f
      (hitWorld w' 7) dynamic' (laterInputs.afterHit 7)
  have bodyRun:=browser_run_trans selectRun (browser_run_trans bodyPrefix childRun)
  have native:=browser_native_return b s' sFinal caller f f w' wFinal _
    (toEList (evconSelect++evconSelected)) (runtimeWord result) (by
      simpa only [toEList,List.map_append] using bodyRun)
  have full:=browser_run_trans prefixRun native
  have fuelEq : fuel-(1+predicateCost)-childCost=fuel-(1+predicateCost+childCost) := by omega
  have stepsEq : steps+BitVec.ofNat 32 (1+predicateCost)+BitVec.ofNat 32 childCost=
      steps+BitVec.ofNat 32 (1+predicateCost+childCost) := by rw [BitVec.add_assoc,←BitVec.ofNat_add]
  rw [fuelEq,stepsEq] at finalState
  have fullEffects:=prefixEffects.trans ((EvaluationEffects.hit w' 7).trans childEffects)
  simp only [List.nil_append] at fullEffects
  exact ⟨_,sFinal,mFinal,wFinal,finishFinal,pendingFinal,hitsFinal,dynamicFinal,full,
    finalState,heapBound,atomBound,resultEncoded,Nat.le_trans prefixGrowth childGrowth,fullEffects,inputFinal⟩

/-- Skipped Evcon uses the CURRENT tail, actual hit8, recursive18 and both early
return labels. Predicate/recursive IHs remain explicit SAME-contract duties. -/
theorem evaluation_evcon_skipped (env : CurrentEvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (effects : AssemblyLisp.PrimitiveEffects) (primitive : PrimitiveCostRelations)
    (spec : PrimitiveCostSpec effects primitive) (observations : PrimitiveSourceEffects effects)
    (st middle out : AssemblyLisp.EvalState) (clauses environment oldClause oldTail test payload clause tail result : Ptr)
    (first second : List X86.BiosEvent) (predicateCost childCost : Nat) (ceiling : EvaluationCeiling)
    (node : AssemblyLisp.fetch st clauses=some (oldClause,oldTail))
    (found : AssemblyLisp.fetch st oldClause=some (test,payload))
    (predicateSource : EvalCost effects primitive st test environment middle (.atom 0) first predicateCost)
    (current : AssemblyLisp.fetch middle clauses=some (clause,tail))
    (predicateIH : EvaluationSimulation env.toEvaluatorRuntime bounds b st middle (.atom 0) first predicateCost ceiling
      (evaluationCall 22 test environment))
    (tailIH : EvaluationSimulation env.toEvaluatorRuntime bounds b middle out result second childCost ceiling
      (evaluationCall 18 tail environment)) :
    EvaluationSimulation env.toEvaluatorRuntime bounds b st out result (first++second)
      (1+predicateCost+childCost) ceiling (evaluationCall 18 clauses environment) := by
  intro fuel finish steps pending hits s m caller w dynamic inputs
  let f:=evconRefetchFrame env.inst clauses environment clause test (.atom 0) tail
  let rest:=toEList evconSelected
  obtain ⟨_,s',m',w',finish',pending',hits',dynamic',prefixRun,laterInputs,_,prefixGrowth,prefixEffects⟩:=
    evaluation_evcon_predicate env bounds b effects primitive spec observations st middle clauses environment
      oldClause oldTail test payload (.atom 0) clause tail first second predicateCost childCost ceiling
      node found predicateSource current predicateIH fuel finish steps pending hits s m caller w dynamic inputs
  obtain ⟨_,skipPrefix⟩:=evcon_skipped_call_prefix env.toEvaluatorRuntime s' caller b w'
    clauses environment clause test tail laterInputs.state.runtime.funcs
  obtain ⟨_,sFinal,mFinal,wFinal,finishFinal,pendingFinal,hitsFinal,dynamicFinal,childRun,
      finalState,heapBound,atomBound,resultEncoded,childGrowth,childEffects,inputFinal⟩:=
    tailIH (fuel-(1+predicateCost)) finish' (steps+BitVec.ofNat 32 (1+predicateCost)) pending' hits' s' m' f
      (hitWorld w' 8) dynamic' (laterInputs.afterHit 8)
  have wrapped:=browser_run_native (browser_run_label
    (browser_run_append (browser_run_label (browser_run_append childRun [.basic .return_]) 0 []) rest) 1 []) caller 1
  have full:=BrowserRun.tail (browser_run_trans prefixRun (browser_run_trans skipPrefix wrapped))
    (.internal (copy_atom_return sFinal caller f (runtimeWord result) rest))
  have fuelEq : fuel-(1+predicateCost)-childCost=fuel-(1+predicateCost+childCost) := by omega
  have stepsEq : steps+BitVec.ofNat 32 (1+predicateCost)+BitVec.ofNat 32 childCost=
      steps+BitVec.ofNat 32 (1+predicateCost+childCost) := by rw [BitVec.add_assoc,←BitVec.ofNat_add]
  rw [fuelEq,stepsEq] at finalState
  have fullEffects:=prefixEffects.trans ((EvaluationEffects.hit w' 8).trans childEffects)
  simp only [List.nil_append] at fullEffects
  exact ⟨_,sFinal,mFinal,wFinal,finishFinal,pendingFinal,hitsFinal,dynamicFinal,full,
    finalState,heapBound,atomBound,resultEncoded,Nat.le_trans prefixGrowth childGrowth,fullEffects,inputFinal⟩

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.EvaluationInputs.afterHit
#print axioms SectorLisp.WasmBridge.RepairedReader.evaluation_evcon_selected
#print axioms SectorLisp.WasmBridge.RepairedReader.evaluation_evcon_skipped
