import SectorLispWasm.RepairedEvaluatorRuntime
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedEvaluationApplicationPrefix

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- The actual QUOTE/COND comparisons skip for every encodable original function
other than those two symbols. No canonical function-tag restriction is introduced. -/
theorem dynamic_application_suffix (env : EvaluatorRuntime) (s : StoreRecord)
    (p environment function arguments : Ptr) (encoded : Encodable function)
    (notQuote : function≠.atom 12) (notCond : function≠.atom 18) :
    ReduceTrans (s,dynamicFieldsFrame env.inst p environment function arguments,toEList dynamicRest)
      (s,dynamicFieldsFrame env.inst p environment function arguments,
        [const32 (runtimeWord function),const32 (runtimeWord arguments),const32 (runtimeWord environment),.basic (.call 20)]) := by
  let f:=dynamicFieldsFrame env.inst p environment function arguments
  have quoteNe : runtimeWord function≠(12:I32) := by
    intro h; exact notQuote (runtimeWord_injective encoded (by change 12<32768; decide) h)
  have condNe : runtimeWord function≠(18:I32) := by
    intro h; exact notCond (runtimeWord_injective encoded (by change 18<32768; decide) h)
  change runtimeWord function≠BitVec.ofNat 32 12 at quoteNe
  change runtimeWord function≠BitVec.ofNat 32 18 at condNe
  have quoteCondition : appRelop (.i .eq) (.int32 (runtimeWord function)) (.int32 12)=false := by
    change decide (runtimeWord function=(12:I32))=false
    simp [quoteNe]
  have condCondition : appRelop (.i .eq) (.int32 (runtimeWord function)) (.int32 18)=false := by
    change decide (runtimeWord function=(18:I32))=false
    simp [condNe]
  have saved : f.locs[2]?=some (.int32 (runtimeWord function)) := by simp [f,dynamicFieldsFrame]
  have quote:=local_relation_false s f 2 (runtimeWord function) 12 .eq EvalCallBody.quoted saved quoteCondition
  have cond:=local_relation_false s f 2 (runtimeWord function) 18 .eq EvalCallBody.conditional saved condCondition
  have load2 : ReduceTuple (s,f,toEList dynamicAfterCond)
      (s,f,[const32 (runtimeWord function),.basic (.getLocal 3),.basic (.getLocal 1),.basic (.call 20)]) :=
    reduce_append (Reduce.getLocal saved) [.basic (.getLocal 3),.basic (.getLocal 1),.basic (.call 20)]
  have load3 : ReduceTuple (s,f,[const32 (runtimeWord function),.basic (.getLocal 3),.basic (.getLocal 1),.basic (.call 20)])
      (s,f,[const32 (runtimeWord function),const32 (runtimeWord arguments),.basic (.getLocal 1),.basic (.call 20)]) :=
    reduce_context (Reduce.getLocal (by simp [f,dynamicFieldsFrame])) [const32 (runtimeWord function)]
      [.basic (.getLocal 1),.basic (.call 20)] rfl
  have load1 : ReduceTuple (s,f,[const32 (runtimeWord function),const32 (runtimeWord arguments),.basic (.getLocal 1),.basic (.call 20)])
      (s,f,[const32 (runtimeWord function),const32 (runtimeWord arguments),const32 (runtimeWord environment),.basic (.call 20)]) :=
    reduce_context (Reduce.getLocal (by simp [f,dynamicFieldsFrame]))
      [const32 (runtimeWord function),const32 (runtimeWord arguments)] [.basic (.call 20)] rfl
  have args : ReduceTrans (s,f,toEList dynamicAfterCond)
      (s,f,[const32 (runtimeWord function),const32 (runtimeWord arguments),const32 (runtimeWord environment),.basic (.call 20)]) :=
    .tail (.tail (.tail .refl load2) load3) load1
  have run:=(reduceTrans_append quote (toEList dynamicAfterQuote)).trans
    ((reduceTrans_append cond (toEList dynamicAfterCond)).trans args)
  simpa only [ReduceTrans,ReduceTuple,dynamic_quote_rest_exact,dynamic_cond_rest_exact,
    dynamicQuoteCheck,dynamicCondCheck,localRelationCheck,toEList,List.map_append,List.nil_append,f] using run

/-- Native21 increments dynamic11, reads the source node and reaches actual
application20. All checks and arguments are executed; no application run is assumed. -/
theorem dynamic_application_call_prefix (env : EvaluatorRuntime) (st : AssemblyLisp.EvalState)
    (fuel finish : Nat) (steps cache pending scratch hits : I32) (s : StoreRecord) (m : Memory)
    (caller : Frame) (p environment function arguments : Ptr)
    (state : EvaluatorState env st.data.next fuel finish steps cache pending scratch hits s m)
    (memory : EvalMemory st m) (instanceEq : caller.inst=env.inst)
    (node : AssemblyLisp.fetch st p=some (function,arguments))
    (notQuote : function≠.atom 12) (notCond : function≠.atom 18) :
    ReduceTrans (s,caller,evaluationCall 21 p environment caller)
      (writeGlobal s 11 {env.dynamicTemplate with val:=.int32 hits} (.int32 (hits+1)),caller,
        [.local 1 (dynamicFieldsFrame env.inst p environment function arguments) [.label 1 []
          [const32 (runtimeWord function),const32 (runtimeWord arguments),const32 (runtimeWord environment),.basic (.call 20)]]]) := by
  have entry:=dynamic_call_prefix env st fuel finish steps cache pending scratch hits s m caller
    p environment function arguments state memory instanceEq node
  have encoded:=memory.fetch_encoded node
  have body:=dynamic_application_suffix env (writeGlobal s 11 {env.dynamicTemplate with val:=.int32 hits} (.int32 (hits+1)))
    p environment function arguments encoded.2.1 notQuote notCond
  exact entry.trans (reduceTrans_native_context body caller 1)

def applicationCall (function arguments environment : Ptr) (_caller : Frame) : List AdministrativeInstruction :=
  [const32 (runtimeWord function),const32 (runtimeWord arguments),const32 (runtimeWord environment),.basic (.call 20)]

/-- Complete ordinary Eval22 outer wrapper with ONE full uniform application20
hypothesis. That hypothesis includes the collector and remains OPEN; this lemma
constructs all outer instructions and BOTH caller returns without assuming a particular run. -/
theorem evaluation_ordinary_wrapper (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (st out : AssemblyLisp.EvalState) (index : Nat) (function arguments environment result : Ptr)
    (events : List X86.BiosEvent) (childCost : Nat) (ceiling : EvaluationCeiling)
    (node : AssemblyLisp.fetch st (.cell index)=some (function,arguments))
    (notQuote : function≠.atom 12) (notCond : function≠.atom 18)
    (childIH : EvaluationSimulation env bounds b st out result events childCost ceiling
      (applicationCall function arguments environment)) :
    EvaluationSimulation env bounds b st out result events (1+childCost) ceiling
      (evaluationCall 22 (.cell index) environment) := by
  intro fuel finish steps pending hits s m caller w dynamic inputs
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
  have cell:=eval_cell_after_tick env st (fuel-1) finish (steps+1) (BitVec.ofNat 32 st.cache.toNat)
    pending (BitVec.ofNat 32 bounds.scratch) hits s1 m index environment function arguments tickState inputs.state.memory node
  obtain ⟨_,cellRun,_⟩:=browser_run_of_reduceTrans cell b w
  have applicationPrefix:=dynamic_application_call_prefix env st (fuel-1) finish (steps+1)
    (BitVec.ofNat 32 st.cache.toNat) pending (BitVec.ofNat 32 bounds.scratch) hits s1 m ready
    (.cell index) environment function arguments tickState inputs.state.memory
    (by simp [ready,f,setLocalFrame,evalCellFrame]) node notQuote notCond
  obtain ⟨_,applicationEntry,_⟩:=browser_run_of_reduceTrans applicationPrefix b w
  have childState : EvaluationState env bounds st (fuel-1) finish (steps+BitVec.ofNat 32 1)
      pending (hits+1) s2 m dynamic :=
    ⟨tickState.afterDynamic,inputs.state.memory,inputs.state.names,inputs.state.pages,inputs.state.protectedAtoms⟩
  have childInputs:=inputs.afterSilent childState (EvaluationEffects.refl w)
    (used:=1) (childCost:=childCost) (by omega) (childCaller:=d) rfl
  obtain ⟨_,sFinal,mFinal,wFinal,finishFinal,pendingFinal,hitsFinal,dynamicFinal,childRun,
      finalState,heapBound,atomBound,resultEncoded,growth,effects,inputFinal⟩:=
    childIH (fuel-1) finish (steps+BitVec.ofNat 32 1) pending (hits+1) s2 m d w dynamic childInputs
  have dynamicReturn:=browser_native_return b s2 sFinal ready d d w wFinal _ _ (runtimeWord result) childRun
  have body:=browser_run_trans cellRun (browser_run_trans applicationEntry dynamicReturn)
  have returned:=browser_native_return b s1 sFinal caller f ready w wFinal _ _ (runtimeWord result) body
  have fuelEq : fuel-1-childCost=fuel-(1+childCost) := by omega
  have stepsEq : steps+BitVec.ofNat 32 1+BitVec.ofNat 32 childCost=steps+BitVec.ofNat 32 (1+childCost) := by
    rw [BitVec.add_assoc,←BitVec.ofNat_add]
  rw [fuelEq,stepsEq] at finalState
  exact ⟨_,sFinal,mFinal,wFinal,finishFinal,pendingFinal,hitsFinal,dynamicFinal,browser_run_trans entryRun returned,
    finalState,heapBound,atomBound,resultEncoded,growth,effects,inputFinal⟩

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.dynamic_application_suffix
#print axioms SectorLisp.WasmBridge.RepairedReader.dynamic_application_call_prefix
#print axioms SectorLisp.WasmBridge.RepairedReader.evaluation_ordinary_wrapper
