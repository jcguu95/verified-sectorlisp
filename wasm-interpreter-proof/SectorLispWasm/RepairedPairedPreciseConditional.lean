import SectorLispWasm.RepairedPairedConditional
import SectorLispWasm.RepairedExactEvaluationPrefix
import SectorLispWasm.RepairedEvaluatorRuntime
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedRawUniformBase
import SectorLispWasm.RepairedRawEvaluationResources
import SectorLispWasm.RepairedEvaluationEvconCases
import SectorLispWasm.RepairedEvalCondControl
import SectorLispWasm.RepairedPairedEvaluationSimulation

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm

/-- The outer conditional consumes the SAME uniform heap-relating Evcon IH.
Original node fields are transported to the actual mapped address. Native22/tick,
native21/dynamic increment, COND18 and both actual caller returns are constructed,
retaining final pairing/map, raw state/counters and ordered observations. -/
theorem paired_precise_evaluation_conditional (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings) (before after : SourceNames)
    (st out : AssemblyLisp.EvalState) (index : Nat) (clauses environment result : Ptr)
    (events : List X86.BiosEvent) (childCost : Nat) (ceiling : EvaluationCeiling)
    (node : AssemblyLisp.fetch st (.cell index)=some (.atom 18,clauses))
    (childIH : PairedPreciseEvaluationSimulation env bounds b st out before after result events childCost ceiling
      (fun sigma => RepairedReader.evaluationCall 18 (mapPtr sigma clauses) (mapPtr sigma environment))) :
    PairedPreciseEvaluationSimulation env bounds b st out before after result events (1+childCost) ceiling
      (fun sigma => RepairedReader.evaluationCall 22 (mapPtr sigma (.cell index)) (mapPtr sigma environment)) := by
  intro actual sigma fuel steps pending hits s m caller w dynamic paired inputs
  have actualNode : AssemblyLisp.fetch actual (.cell (sigma index))=some (.atom 18,mapPtr sigma clauses) := by
    simpa only [mapPtr] using paired_original_fetch paired.heap paired.included paired.atoms inputs.state node
  let f:=RepairedReader.evalCellFrame env.inst (sigma index) (mapPtr sigma environment)
  let ready:=setLocalFrame f 2 (.int32 (copyIndex (runtimeWord (.cell (sigma index)))))
  let d:=RepairedReader.dynamicFieldsFrame env.inst (.cell (sigma index)) (mapPtr sigma environment) (.atom 18) (mapPtr sigma clauses)
  let rest:=toEList RepairedReader.dynamicAfterCond
  let s1:=scanTickStore env.toScanRuntime s fuel steps
  let s2:=writeGlobal s1 11 {env.dynamicTemplate with val:=.int32 hits} (.int32 (hits+1))
  have positive : 0<fuel := by have enough:=inputs.enough; omega
  have tickState:=inputs.state.runtime.afterTick positive
  have native:=RepairedReader.read_native_tick_entry inputs.state.runtime.toReadRuntimeState positive caller inputs.instanceEq
    22 env.evalAddress [.i32,.i32] [.i32] [.int32 (runtimeWord (.cell (sigma index))),.int32 (runtimeWord (mapPtr sigma environment))]
    (EvalBody.nilCheck 0++EvalBody.evalRest) env.evalBinding env.evalClosure rfl
  have entered : ReduceTrans (s,caller,RepairedReader.evaluationCall 22 (.cell (sigma index)) (mapPtr sigma environment) caller)
      (s1,caller,[.local 1 f [.label 1 [] (toEList (EvalBody.nilCheck 0++EvalBody.evalRest))]]) := by
    simpa [RepairedReader.evaluationCall,s1,f,vToEList,nZeros,RepairedReader.evalCellFrame,const32,Int.zero,bitzero] using native
  obtain ⟨_,entryRun,_⟩:=browser_run_of_reduceTrans entered b w
  have cell:=RepairedReader.eval_cell_after_tick env actual (fuel-1) before.finish (steps+1) (BitVec.ofNat 32 actual.cache.toNat)
    pending (BitVec.ofNat 32 bounds.scratch) hits s1 m (sigma index) (mapPtr sigma environment) (.atom 18) (mapPtr sigma clauses)
    tickState inputs.state.memory actualNode
  obtain ⟨_,cellRun,_⟩:=browser_run_of_reduceTrans cell b w
  obtain ⟨_,condPrefix⟩:=RepairedReader.dynamic_cond_call_prefix env actual (fuel-1) before.finish (steps+1)
    (BitVec.ofNat 32 actual.cache.toNat) pending (BitVec.ofNat 32 bounds.scratch) hits s1 m ready b w
    (.cell (sigma index)) (mapPtr sigma environment) (mapPtr sigma clauses) tickState inputs.state.memory (by simp [ready,f,setLocalFrame,RepairedReader.evalCellFrame]) actualNode
  have childState : RawRecordEvaluationState env bounds actual before (fuel-1) (steps+BitVec.ofNat 32 1)
      pending (hits+1) s2 m dynamic :=
    ⟨tickState.afterDynamic,inputs.state.memory,inputs.state.nameMemory,inputs.state.pages,inputs.state.records,inputs.state.fields⟩
  have childInputs:=inputs.afterSilent childState (EvaluationEffects.hit w 3)
    (used:=1) (childCost:=childCost) (by omega) (childCaller:=d) rfl
  obtain ⟨actualFinal,tau,pairedFinal,saved,_,sFinal,mFinal,wFinal,pendingFinal,hitsFinal,dynamicFinal,childRun,
      finalState,heapBound,atomBound,resultEncoded,growth,effects,inputFinal⟩:=
    childIH actual sigma (fuel-1) (steps+BitVec.ofNat 32 1) pending (hits+1) s2 m d (hitWorld w 3) dynamic paired childInputs
  have wrapped:=browser_run_native (browser_run_label
    (browser_run_append (browser_run_label (browser_run_append childRun [.basic .return_]) 0 []) rest) 1 []) ready 1
  have dynamicReturn:=BrowserRun.tail (browser_run_trans condPrefix wrapped)
    (.internal (copy_atom_return sFinal ready d (runtimeWord (mapPtr tau result)) rest))
  have body:=browser_run_trans cellRun dynamicReturn
  have returned:=browser_native_return b s1 sFinal caller f ready w wFinal _ _ (runtimeWord (mapPtr tau result)) body
  have fuelEq : fuel-1-childCost=fuel-(1+childCost) := by omega
  have stepsEq : steps+BitVec.ofNat 32 1+BitVec.ofNat 32 childCost=steps+BitVec.ofNat 32 (1+childCost) := by
    rw [BitVec.add_assoc,←BitVec.ofNat_add]
  rw [fuelEq,stepsEq] at finalState
  have fullEffects : EvaluationEffects w wFinal events := by
    simpa only [List.nil_append] using (EvaluationEffects.hit w 3).trans effects
  refine ⟨actualFinal,tau,pairedFinal,saved,?_⟩
  exact ⟨_,sFinal,mFinal,wFinal,pendingFinal,hitsFinal,dynamicFinal,browser_run_trans entryRun returned,
    finalState,heapBound,atomBound,resultEncoded,growth,fullEffects,inputFinal⟩

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evaluation_conditional
