import SectorLispWasm.RepairedEvaluatorRuntime
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedNamedEvaluationBase
import SectorLispWasm.RepairedEvaluationPrefix
import SectorLispWasm.RepairedEvconRepair
import SectorLispWasm.RepairedEvconSkipped

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- Construct current guardless Evcon18, the predicate Eval22 and CURRENT
post-predicate clause/tail refetch. The uniform predicate IH supplies the full
post-state; SOURCE/actual effects derive all later-child inputs. -/
theorem named_evaluation_evcon_predicate (env : CurrentEvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (metadata : PrimitiveSourceMetadata) (before namedMiddle : SourceNames)
    (st middle : AssemblyLisp.EvalState) (clauses environment oldClause oldTail test payload predicate clause tail : Ptr)
    (first second : List X86.BiosEvent) (predicateCost childCost : Nat) (ceiling : EvaluationCeiling)
    (node : AssemblyLisp.fetch st clauses=some (oldClause,oldTail))
    (found : AssemblyLisp.fetch st oldClause=some (test,payload))
    (predicateSource : NamedEvalCost metadata st test environment middle predicate first predicateCost before namedMiddle)
    (current : AssemblyLisp.fetch middle clauses=some (clause,tail))
    (predicateIH : NamedEvaluationSimulation env.toEvaluatorRuntime bounds b st middle before namedMiddle predicate first predicateCost ceiling
      (evaluationCall 22 test environment))
    (fuel : Nat) (steps pending hits : I32) (s : StoreRecord) (m : Memory)
    (caller : Frame) (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (inputs : EvaluationInputs env.toEvaluatorRuntime bounds st (first++second) (1+predicateCost+childCost)
      ceiling fuel before.finish steps pending hits s caller m w dynamic)
    (named : NamedEvaluationState env.toEvaluatorRuntime bounds st before fuel steps pending hits s m dynamic) :
    ∃ actions s' m' w' pending' hits' dynamic',
      BrowserRun b actions ⟨s,caller,evaluationCall 18 clauses environment caller,w⟩
        ⟨s',caller,[.local 1 (evconRefetchFrame env.inst clauses environment clause test predicate tail)
          [.label 1 [] (toEList (evconSelect++evconSelected))]],w'⟩ ∧
      NamedEvaluationState env.toEvaluatorRuntime bounds middle namedMiddle (fuel-(1+predicateCost))
        (steps+BitVec.ofNat 32 (1+predicateCost)) pending' hits' s' m' dynamic' ∧
      EvaluationInputs env.toEvaluatorRuntime bounds middle second childCost ceiling (fuel-(1+predicateCost)) namedMiddle.finish
        (steps+BitVec.ofNat 32 (1+predicateCost)) pending' hits' s'
        (evconRefetchFrame env.inst clauses environment clause test predicate tail) m' w' dynamic' ∧
      Encodable predicate ∧ lengthMem m≤lengthMem m' ∧ EvaluationEffects w w' first := by
  let s1:=scanTickStore env.toScanRuntime s fuel steps
  let f:=evconTestFrame env.inst clauses environment oldClause test
  let saved:=evconPredicateFrame env.inst clauses environment oldClause test predicate
  let ready:=evconRefetchFrame env.inst clauses environment clause test predicate tail
  have positive : 0<fuel := by have enough:=inputs.enough; omega
  have tickState : EvaluationState env.toEvaluatorRuntime bounds st (fuel-1) before.finish (steps+1)
      pending hits s1 m dynamic :=
    ⟨inputs.state.runtime.afterTick positive,inputs.state.memory,inputs.state.names,inputs.state.pages,inputs.state.protectedAtoms⟩
  have firstBase:=inputs.tracePrefix (ceilingCost:=1+predicateCost) (by omega)
  have firstInputs:=firstBase.afterSilent tickState (EvaluationEffects.refl w)
    (used:=1) (childCost:=predicateCost) (by omega) (childCaller:=f) rfl
  obtain ⟨predActions,s',m',w',pending',hits',dynamic',predRun,predState,heapBound,atomBound,
      predEncoded,growth,predEffects,_⟩:=
    predicateIH (fuel-1) (steps+1) pending hits s1 m f w dynamic firstInputs ⟨tickState,named.records⟩
  have fuelEq : fuel-1-predicateCost=fuel-(1+predicateCost) := by omega
  have stepsEq : steps+1+BitVec.ofNat 32 predicateCost=steps+BitVec.ofNat 32 (1+predicateCost) := by
    rw [BitVec.add_assoc,show (1:I32)=BitVec.ofNat 32 1 from rfl,←BitVec.ofNat_add]
  rw [fuelEq,stepsEq] at predState
  have laterInputs:=inputs.afterPrefix (named_eval_source_trace predicateSource)
    predEffects predState.state heapBound atomBound growth (used:=1+predicateCost) (childCost:=childCost)
    (by omega) (childCaller:=ready) rfl
  have entry:=evcon_repair_test_call_prefix env.toEvconRepairRuntime st fuel before.finish steps
    (BitVec.ofNat 32 st.cache.toNat) pending (BitVec.ofNat 32 bounds.scratch) s m caller
    clauses environment oldClause oldTail test payload inputs.state.runtime.toReadRuntimeState
    inputs.state.memory positive inputs.instanceEq node found
  obtain ⟨entryActions,entryRun,_⟩:=browser_run_of_reduceTrans entry b w
  have save : ReduceTuple (s',f,[const32 (runtimeWord predicate),.basic (.setLocal 4)]) (s',saved,[]) := by
    simpa only [f,saved,evconTestFrame,evconPredicateFrame,setLocalFrame,List.set_cons_zero,List.set_cons_succ] using
      evcon_save_predicate s' f (runtimeWord predicate) (by simp [f,evconTestFrame])
  have refetch:=evcon_refetch_correct env.toEvaluatorRuntime middle (fuel-(1+predicateCost)) namedMiddle.finish
    (steps+BitVec.ofNat 32 (1+predicateCost)) (BitVec.ofNat 32 middle.cache.toNat) pending'
    (BitVec.ofNat 32 bounds.scratch) hits' s' m' clauses environment oldClause test predicate clause tail
    predState.state.runtime predState.state.memory current
  have continued : ReduceTrans (s',f,[const32 (runtimeWord predicate)]++toEList evconAfterTest)
      (s',ready,toEList (evconSelect++evconSelected)) := by
    simpa only [ReduceTrans,ReduceTuple,evcon_after_test_exact,toEList,List.map_append,List.map_cons,List.map_nil,
      List.cons_append,List.nil_append,List.append_assoc,saved,ready] using
      (FromMathlib.Relation.ReflTransGen.tail .refl
        (reduce_append save (toEList (evconRefetch++evconSelect++evconSelected)))).trans
      (reduceTrans_append refetch (toEList (evconSelect++evconSelected)))
  obtain ⟨continueActions,continueRun,_⟩:=browser_run_of_reduceTrans continued b w'
  have body:=browser_run_trans (browser_run_append predRun (toEList evconAfterTest)) continueRun
  have full:=browser_run_trans entryRun (browser_run_native (browser_run_label body 1 []) caller 1)
  exact ⟨_,s',m',w',pending',hits',dynamic',full,predState,laterInputs,predEncoded,growth,predEffects⟩

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.named_evaluation_evcon_predicate
