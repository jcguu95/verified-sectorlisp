import SectorLispWasm.RepairedExactEvaluationPrefix
import SectorLispWasm.RepairedPairedOrdinary
import SectorLispWasm.RepairedExactEvaluationInputs
import SectorLispWasm.RepairedPairedEvaluationSimulation
import SectorLispWasm.RepairedRawEvaluationOrdinary

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm

private theorem precise_mapped_not_atom (sigma : Nat → Nat) {pointer : Ptr} {symbol : Nat}
    (different : pointer≠.atom symbol) : mapPtr sigma pointer≠.atom symbol := by
  cases pointer with
  | atom value => simpa only [mapPtr,Ptr.atom.injEq] using different
  | cell address =>
    change Ptr.cell (sigma address)≠Ptr.atom symbol
    intro impossible
    cases impossible

/-- Ordinary Eval22 consumes the SAME uniform heap-relating application20 IH,
including an actual mapped source node, tick/native21/dynamic increment and both
caller returns. It carries the entire child final paired result, not an exact
preselected target heap. Full application and original source duties are separate. -/
theorem paired_precise_evaluation_ordinary (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (before after : SourceNames) (st out : AssemblyLisp.EvalState) (index : Nat)
    (function arguments environment result : Ptr) (events : List X86.BiosEvent)
    (childCost : Nat) (ceiling : EvaluationCeiling)
    (node : AssemblyLisp.fetch st (.cell index)=some (function,arguments))
    (notQuote : function≠.atom 12) (notCond : function≠.atom 18)
    (childIH : PairedPreciseEvaluationSimulation env bounds b st out before after result events childCost ceiling
      (fun sigma => RepairedReader.applicationCall (mapPtr sigma function) (mapPtr sigma arguments) (mapPtr sigma environment))) :
    PairedPreciseEvaluationSimulation env bounds b st out before after result events (1+childCost) ceiling
      (fun sigma => RepairedReader.evaluationCall 22 (mapPtr sigma (.cell index)) (mapPtr sigma environment)) := by
  intro actual sigma fuel steps pending hits s m caller w dynamic paired inputs
  let f:=RepairedReader.evalCellFrame env.inst (sigma index) (mapPtr sigma environment)
  let ready:=setLocalFrame f 2 (.int32 (copyIndex (runtimeWord (.cell (sigma index)))))
  let d:=RepairedReader.dynamicFieldsFrame env.inst (.cell (sigma index)) (mapPtr sigma environment)
    (mapPtr sigma function) (mapPtr sigma arguments)
  let s1:=scanTickStore env.toScanRuntime s fuel steps
  let s2:=writeGlobal s1 11 {env.dynamicTemplate with val:=.int32 hits} (.int32 (hits+1))
  have positive : 0<fuel := by have enough:=inputs.enough; omega
  have tickState:=inputs.state.runtime.afterTick positive
  have actualNode : AssemblyLisp.fetch actual (.cell (sigma index))=some (mapPtr sigma function,mapPtr sigma arguments) :=
    paired_original_fetch paired.heap paired.included paired.atoms inputs.state node
  have native:=RepairedReader.read_native_tick_entry inputs.state.runtime.toReadRuntimeState positive caller inputs.instanceEq
    22 env.evalAddress [.i32,.i32] [.i32]
    [.int32 (runtimeWord (.cell (sigma index))),.int32 (runtimeWord (mapPtr sigma environment))]
    (EvalBody.nilCheck 0++EvalBody.evalRest) env.evalBinding env.evalClosure rfl
  have entered : ReduceTrans (s,caller,RepairedReader.evaluationCall 22 (.cell (sigma index)) (mapPtr sigma environment) caller)
      (s1,caller,[.local 1 f [.label 1 [] (toEList (EvalBody.nilCheck 0++EvalBody.evalRest))]]) := by
    simpa [RepairedReader.evaluationCall,s1,f,vToEList,nZeros,RepairedReader.evalCellFrame,const32,Int.zero,bitzero] using native
  obtain ⟨_,entryRun,_⟩:=browser_run_of_reduceTrans entered b w
  have cell:=RepairedReader.eval_cell_after_tick env actual (fuel-1) before.finish (steps+1)
    (BitVec.ofNat 32 actual.cache.toNat) pending (BitVec.ofNat 32 bounds.scratch) hits s1 m (sigma index)
    (mapPtr sigma environment) (mapPtr sigma function) (mapPtr sigma arguments) tickState inputs.state.memory actualNode
  obtain ⟨_,cellRun,_⟩:=browser_run_of_reduceTrans cell b w
  have applicationPrefix:=RepairedReader.dynamic_application_call_prefix env actual (fuel-1) before.finish (steps+1)
    (BitVec.ofNat 32 actual.cache.toNat) pending (BitVec.ofNat 32 bounds.scratch) hits s1 m ready
    (.cell (sigma index)) (mapPtr sigma environment) (mapPtr sigma function) (mapPtr sigma arguments)
    tickState inputs.state.memory (by simp [ready,f,setLocalFrame,RepairedReader.evalCellFrame])
    actualNode (precise_mapped_not_atom sigma notQuote) (precise_mapped_not_atom sigma notCond)
  obtain ⟨_,applicationEntry,_⟩:=browser_run_of_reduceTrans applicationPrefix b w
  have childState : RawRecordEvaluationState env bounds actual before (fuel-1) (steps+BitVec.ofNat 32 1)
      pending (hits+1) s2 m dynamic :=
    ⟨tickState.afterDynamic,inputs.state.memory,inputs.state.nameMemory,inputs.state.pages,inputs.state.records,inputs.state.fields⟩
  have childInputs:=inputs.afterSilent childState (EvaluationEffects.refl w)
    (used:=1) (childCost:=childCost) (by omega) (childCaller:=d) rfl
  obtain ⟨actualFinal,tau,pairedFinal,saved,_,sFinal,mFinal,wFinal,pendingFinal,hitsFinal,dynamicFinal,childRun,
      finalState,heapBound,atomBound,resultEncoded,growth,effects,inputFinal⟩:=
    childIH actual sigma (fuel-1) (steps+BitVec.ofNat 32 1) pending (hits+1) s2 m d w dynamic paired childInputs
  have dynamicReturn:=browser_native_return b s2 sFinal ready d d w wFinal _ _ (runtimeWord (mapPtr tau result)) childRun
  have body:=browser_run_trans cellRun (browser_run_trans applicationEntry dynamicReturn)
  have returned:=browser_native_return b s1 sFinal caller f ready w wFinal _ _ (runtimeWord (mapPtr tau result)) body
  have fuelEq : fuel-1-childCost=fuel-(1+childCost) := by omega
  have stepsEq : steps+BitVec.ofNat 32 1+BitVec.ofNat 32 childCost=steps+BitVec.ofNat 32 (1+childCost) := by
    rw [BitVec.add_assoc,←BitVec.ofNat_add]
  rw [fuelEq,stepsEq] at finalState
  refine ⟨actualFinal,tau,pairedFinal,saved,?_⟩
  exact ⟨_,sFinal,mFinal,wFinal,pendingFinal,hitsFinal,dynamicFinal,browser_run_trans entryRun returned,
    finalState,heapBound,atomBound,resultEncoded,growth,effects,inputFinal⟩

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evaluation_ordinary
