import SectorLispWasm.RepairedEvaluatorRuntime
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedRecordUniformBase
import SectorLispWasm.RepairedRecordEvaluationResources
import SectorLispWasm.RepairedEvaluationEvconCases
import SectorLispWasm.RepairedEvalCondControl

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- Full actual conditional Eval22: native entry/tick, cell address/index/static
skip, native21/dynamic increment, COND18 transfer and both original caller returns.
Only the SAME uniform Evcon child IH remains a source mutual-induction duty. -/
theorem record_evaluation_conditional (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings) (before after : SourceNames)
    (st out : AssemblyLisp.EvalState) (index : Nat) (clauses environment result : Ptr)
    (events : List X86.BiosEvent) (childCost : Nat) (ceiling : EvaluationCeiling)
    (node : AssemblyLisp.fetch st (.cell index)=some (.atom 18,clauses))
    (childIH : RecordEvaluationSimulation env bounds b st out before after result events childCost ceiling
      (evaluationCall 18 clauses environment)) :
    RecordEvaluationSimulation env bounds b st out before after result events (1+childCost) ceiling
      (evaluationCall 22 (.cell index) environment) := by
  intro fuel steps pending hits s m caller w dynamic inputs
  let f:=evalCellFrame env.inst index environment
  let ready:=setLocalFrame f 2 (.int32 (copyIndex (runtimeWord (.cell index))))
  let d:=dynamicFieldsFrame env.inst (.cell index) environment (.atom 18) clauses
  let rest:=toEList dynamicAfterCond
  let s1:=scanTickStore env.toScanRuntime s fuel steps
  let s2:=writeGlobal s1 11 {env.dynamicTemplate with val:=.int32 hits} (.int32 (hits+1))
  have positive : 0<fuel := by have enough:=inputs.enough; omega
  have tickState:=inputs.state.runtime.afterTick positive
  have native:=read_native_tick_entry inputs.state.runtime.toReadRuntimeState positive caller inputs.instanceEq
    22 env.evalAddress [.i32,.i32] [.i32] [.int32 (runtimeWord (.cell index)),.int32 (runtimeWord environment)]
    (EvalBody.nilCheck 0++EvalBody.evalRest) env.evalBinding env.evalClosure rfl
  have entered : ReduceTrans (s,caller,evaluationCall 22 (.cell index) environment caller)
      (s1,caller,[.local 1 f [.label 1 [] (toEList (EvalBody.nilCheck 0++EvalBody.evalRest))]]) := by
    simpa [evaluationCall,s1,f,vToEList,nZeros,evalCellFrame,const32,Int.zero,bitzero] using native
  obtain ⟨_,entryRun,_⟩:=browser_run_of_reduceTrans entered b w
  have cell:=eval_cell_after_tick env st (fuel-1) before.finish (steps+1) (BitVec.ofNat 32 st.cache.toNat)
    pending (BitVec.ofNat 32 bounds.scratch) hits s1 m index environment (.atom 18) clauses
    tickState inputs.state.memory node
  obtain ⟨_,cellRun,_⟩:=browser_run_of_reduceTrans cell b w
  obtain ⟨_,condPrefix⟩:=dynamic_cond_call_prefix env st (fuel-1) before.finish (steps+1)
    (BitVec.ofNat 32 st.cache.toNat) pending (BitVec.ofNat 32 bounds.scratch) hits s1 m ready b w
    (.cell index) environment clauses tickState inputs.state.memory (by simp [ready,f,setLocalFrame,evalCellFrame]) node
  have childState : RecordEvaluationState env bounds st before (fuel-1) (steps+BitVec.ofNat 32 1)
      pending (hits+1) s2 m dynamic :=
    ⟨tickState.afterDynamic,inputs.state.memory,inputs.state.nameMemory,inputs.state.pages,inputs.state.records,inputs.state.fields⟩
  have childInputs:=inputs.afterSilent childState (EvaluationEffects.hit w 3)
    (used:=1) (childCost:=childCost) (by omega) (childCaller:=d) rfl
  obtain ⟨_,sFinal,mFinal,wFinal,pendingFinal,hitsFinal,dynamicFinal,childRun,
      finalState,heapBound,atomBound,resultEncoded,growth,effects,inputFinal⟩:=
    childIH (fuel-1) (steps+BitVec.ofNat 32 1) pending (hits+1) s2 m d (hitWorld w 3) dynamic childInputs
  have wrapped:=browser_run_native (browser_run_label
    (browser_run_append (browser_run_label (browser_run_append childRun [.basic .return_]) 0 []) rest) 1 []) ready 1
  have dynamicReturn:=BrowserRun.tail (browser_run_trans condPrefix wrapped)
    (.internal (copy_atom_return sFinal ready d (runtimeWord result) rest))
  have body:=browser_run_trans cellRun dynamicReturn
  have returned:=browser_native_return b s1 sFinal caller f ready w wFinal _ _ (runtimeWord result) body
  have fuelEq : fuel-1-childCost=fuel-(1+childCost) := by omega
  have stepsEq : steps+BitVec.ofNat 32 1+BitVec.ofNat 32 childCost=steps+BitVec.ofNat 32 (1+childCost) := by
    rw [BitVec.add_assoc,←BitVec.ofNat_add]
  rw [fuelEq,stepsEq] at finalState
  have fullEffects : EvaluationEffects w wFinal events := by
    simpa only [List.nil_append] using (EvaluationEffects.hit w 3).trans effects
  exact ⟨_,sFinal,mFinal,wFinal,pendingFinal,hitsFinal,dynamicFinal,browser_run_trans entryRun returned,
    finalState,heapBound,atomBound,resultEncoded,growth,fullEffects,inputFinal⟩

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.record_evaluation_conditional
