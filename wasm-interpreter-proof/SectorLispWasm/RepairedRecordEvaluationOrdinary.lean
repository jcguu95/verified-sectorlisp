import SectorLispWasm.RepairedEvaluatorRuntime
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedRecordUniformBase
import SectorLispWasm.RepairedRecordEvaluationResources
import SectorLispWasm.RepairedEvaluationOrdinary

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- Complete ordinary Eval22 outer wrapper with ONE full uniform application20
hypothesis. The separate complete application theorem constructs its collector; this lemma
constructs all outer instructions and BOTH caller returns without assuming a particular run. -/
theorem record_evaluation_ordinary_wrapper (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings) (before after : SourceNames)
    (st out : AssemblyLisp.EvalState) (index : Nat) (function arguments environment result : Ptr)
    (events : List X86.BiosEvent) (childCost : Nat) (ceiling : EvaluationCeiling)
    (node : AssemblyLisp.fetch st (.cell index)=some (function,arguments))
    (notQuote : function≠.atom 12) (notCond : function≠.atom 18)
    (childIH : RecordEvaluationSimulation env bounds b st out before after result events childCost ceiling
      (applicationCall function arguments environment)) :
    RecordEvaluationSimulation env bounds b st out before after result events (1+childCost) ceiling
      (evaluationCall 22 (.cell index) environment) := by
  intro fuel steps pending hits s m caller w dynamic inputs
  let f:=evalCellFrame env.inst index environment
  let ready:=setLocalFrame f 2 (.int32 (copyIndex (runtimeWord (.cell index))))
  let d:=dynamicFieldsFrame env.inst (.cell index) environment function arguments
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
    pending (BitVec.ofNat 32 bounds.scratch) hits s1 m index environment function arguments tickState inputs.state.memory node
  obtain ⟨_,cellRun,_⟩:=browser_run_of_reduceTrans cell b w
  have applicationPrefix:=dynamic_application_call_prefix env st (fuel-1) before.finish (steps+1)
    (BitVec.ofNat 32 st.cache.toNat) pending (BitVec.ofNat 32 bounds.scratch) hits s1 m ready
    (.cell index) environment function arguments tickState inputs.state.memory
    (by simp [ready,f,setLocalFrame,evalCellFrame]) node notQuote notCond
  obtain ⟨_,applicationEntry,_⟩:=browser_run_of_reduceTrans applicationPrefix b w
  have childState : RecordEvaluationState env bounds st before (fuel-1) (steps+BitVec.ofNat 32 1)
      pending (hits+1) s2 m dynamic :=
    ⟨tickState.afterDynamic,inputs.state.memory,inputs.state.nameMemory,inputs.state.pages,inputs.state.records,inputs.state.fields⟩
  have childInputs:=inputs.afterSilent childState (EvaluationEffects.refl w)
    (used:=1) (childCost:=childCost) (by omega) (childCaller:=d) rfl
  obtain ⟨_,sFinal,mFinal,wFinal,pendingFinal,hitsFinal,dynamicFinal,childRun,
      finalState,heapBound,atomBound,resultEncoded,growth,effects,inputFinal⟩:=
    childIH (fuel-1) (steps+BitVec.ofNat 32 1) pending (hits+1) s2 m d w dynamic childInputs
  have dynamicReturn:=browser_native_return b s2 sFinal ready d d w wFinal _ _ (runtimeWord result) childRun
  have body:=browser_run_trans cellRun (browser_run_trans applicationEntry dynamicReturn)
  have returned:=browser_native_return b s1 sFinal caller f ready w wFinal _ _ (runtimeWord result) body
  have fuelEq : fuel-1-childCost=fuel-(1+childCost) := by omega
  have stepsEq : steps+BitVec.ofNat 32 1+BitVec.ofNat 32 childCost=steps+BitVec.ofNat 32 (1+childCost) := by
    rw [BitVec.add_assoc,←BitVec.ofNat_add]
  rw [fuelEq,stepsEq] at finalState
  exact ⟨_,sFinal,mFinal,wFinal,pendingFinal,hitsFinal,dynamicFinal,browser_run_trans entryRun returned,
    finalState,heapBound,atomBound,resultEncoded,growth,effects,inputFinal⟩

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.record_evaluation_ordinary_wrapper
