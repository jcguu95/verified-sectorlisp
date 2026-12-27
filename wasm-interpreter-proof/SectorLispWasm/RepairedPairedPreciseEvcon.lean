import SectorLispWasm.RepairedPairedEvcon
import SectorLispWasm.RepairedExactEvaluationPrefix
import SectorLispWasm.RepairedExactEvaluationHit
import SectorLispWasm.RepairedPairedEvaluationSimulation
import SectorLispWasm.RepairedRawEvaluationResources
import SectorLispWasm.RepairedExactEvaluationHit
import SectorLispWasm.RepairedEvconRepair
import SectorLispWasm.RepairedEvconSkipped
import SectorLispWasm.RepairedEvaluationEvconCases

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm

/-- Current guardless Evcon18 consumes one uniform heap-relating predicate IH.
Entry fields use the initial map; after the child, CURRENT source fields and
saved-map continuity derive the actual refetch. The real local/label context,
full actual state and later-child resources are constructed. No pre-child field
identity or future target child execution is assumed. -/
theorem paired_precise_evaluation_evcon_predicate (env : RepairedReader.CurrentEvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (before namedMiddle : SourceNames)
    (st middle actual : AssemblyLisp.EvalState) (sigma : Nat → Nat)
    (clauses environment oldClause oldTail test payload predicate clause tail : Ptr)
    (first second : List X86.BiosEvent) (predicateCost childCost : Nat) (ceiling : EvaluationCeiling)
    (node : AssemblyLisp.fetch st clauses=some (oldClause,oldTail))
    (found : AssemblyLisp.fetch st oldClause=some (test,payload))
    (oldClauses : OldPtr st.data.next clauses)
    (predicateSource : SourceTraceEffects st middle first)
    (current : AssemblyLisp.fetch middle clauses=some (clause,tail))
    (predicateIH : PairedPreciseEvaluationSimulation env.toEvaluatorRuntime bounds b st middle before namedMiddle
      predicate first predicateCost ceiling
      (fun sigma => RepairedReader.evaluationCall 22 (mapPtr sigma test) (mapPtr sigma environment)))
    (fuel : Nat) (steps pending hits : I32) (s : StoreRecord) (m : Memory)
    (caller : Frame) (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (paired : PairedEvaluationState st actual sigma before)
    (inputs : RawRecordExactEvaluationInputs env.toEvaluatorRuntime bounds actual (first++second) (1+predicateCost+childCost)
      ceiling before fuel steps pending hits s caller m w dynamic) :
    ∃ actualMiddle tau, PairedEvaluationState middle actualMiddle tau namedMiddle ∧
      SavedPairMap st.data.next sigma tau ∧
    ∃ actions s' m' w' pending' hits' dynamic',
      BrowserRun b actions ⟨s,caller,RepairedReader.evaluationCall 18 (mapPtr sigma clauses) (mapPtr sigma environment) caller,w⟩
        ⟨s',caller,[.local 1 (RepairedReader.evconRefetchFrame env.inst (mapPtr sigma clauses) (mapPtr sigma environment)
          (mapPtr tau clause) (mapPtr sigma test) (mapPtr tau predicate) (mapPtr tau tail))
          [.label 1 [] (toEList (RepairedReader.evconSelect++RepairedReader.evconSelected))]],w'⟩ ∧
      RawRecordEvaluationState env.toEvaluatorRuntime bounds actualMiddle namedMiddle (fuel-(1+predicateCost))
        (steps+BitVec.ofNat 32 (1+predicateCost)) pending' hits' s' m' dynamic' ∧
      RawRecordExactEvaluationInputs env.toEvaluatorRuntime bounds actualMiddle second childCost ceiling namedMiddle (fuel-(1+predicateCost))
        (steps+BitVec.ofNat 32 (1+predicateCost)) pending' hits' s'
        (RepairedReader.evconRefetchFrame env.inst (mapPtr sigma clauses) (mapPtr sigma environment)
          (mapPtr tau clause) (mapPtr sigma test) (mapPtr tau predicate) (mapPtr tau tail)) m' w' dynamic' ∧
      Encodable (mapPtr tau predicate) ∧ lengthMem m≤lengthMem m' ∧ EvaluationEffects w w' first := by
  let s1:=scanTickStore env.toScanRuntime s fuel steps
  let f:=RepairedReader.evconTestFrame env.inst (mapPtr sigma clauses) (mapPtr sigma environment)
    (mapPtr sigma oldClause) (mapPtr sigma test)
  have positive : 0<fuel := by have enough:=inputs.enough; omega
  have tickState : RawRecordEvaluationState env.toEvaluatorRuntime bounds actual before (fuel-1) (steps+1)
      pending hits s1 m dynamic :=
    ⟨inputs.state.runtime.afterTick positive,inputs.state.memory,inputs.state.nameMemory,inputs.state.pages,inputs.state.records,inputs.state.fields⟩
  have firstBase:=inputs.tracePrefix (ceilingCost:=1+predicateCost) (by omega)
  have firstInputs:=firstBase.afterSilent tickState (EvaluationEffects.refl w)
    (used:=1) (childCost:=predicateCost) (by omega) (childCaller:=f) rfl
  obtain ⟨actualMiddle,tau,pairedMiddle,savedMap,predActions,s',m',w',pending',hits',dynamic',predRun,
      predState,heapBound,atomBound,predEncoded,growth,predEffects,_⟩:=
    predicateIH actual sigma (fuel-1) (steps+1) pending hits s1 m f w dynamic paired firstInputs
  let saved:=RepairedReader.evconPredicateFrame env.inst (mapPtr sigma clauses) (mapPtr sigma environment)
    (mapPtr sigma oldClause) (mapPtr sigma test) (mapPtr tau predicate)
  let ready:=RepairedReader.evconRefetchFrame env.inst (mapPtr sigma clauses) (mapPtr sigma environment)
    (mapPtr tau clause) (mapPtr sigma test) (mapPtr tau predicate) (mapPtr tau tail)
  have fuelEq : fuel-1-predicateCost=fuel-(1+predicateCost) := by omega
  have stepsEq : steps+1+BitVec.ofNat 32 predicateCost=steps+BitVec.ofNat 32 (1+predicateCost) := by
    rw [BitVec.add_assoc,show (1:I32)=BitVec.ofNat 32 1 from rfl,←BitVec.ofNat_add]
  rw [fuelEq,stepsEq] at predState
  have laterInputs:=inputs.afterPrefix (paired.trace pairedMiddle predicateSource)
    predEffects predState heapBound atomBound growth (used:=1+predicateCost) (childCost:=childCost)
    (by omega) (childCaller:=ready) rfl
  have actualNode:=paired_original_fetch paired.heap paired.included paired.atoms inputs.state node
  have actualFound:=paired_original_fetch paired.heap paired.included paired.atoms inputs.state found
  have actualCurrent:=saved_pair_current_fetch pairedMiddle.heap savedMap pairedMiddle.included
    pairedMiddle.atoms predState oldClauses current
  have entry:=RepairedReader.evcon_repair_test_call_prefix env.toEvconRepairRuntime actual fuel before.finish steps
    (BitVec.ofNat 32 actual.cache.toNat) pending (BitVec.ofNat 32 bounds.scratch) s m caller
    (mapPtr sigma clauses) (mapPtr sigma environment) (mapPtr sigma oldClause) (mapPtr sigma oldTail)
    (mapPtr sigma test) (mapPtr sigma payload) inputs.state.runtime.toReadRuntimeState
    inputs.state.memory positive inputs.instanceEq actualNode actualFound
  obtain ⟨entryActions,entryRun,_⟩:=browser_run_of_reduceTrans entry b w
  have save : ReduceTuple (s',f,[const32 (runtimeWord (mapPtr tau predicate)),.basic (.setLocal 4)]) (s',saved,[]) := by
    simpa only [f,saved,RepairedReader.evconTestFrame,RepairedReader.evconPredicateFrame,setLocalFrame,List.set_cons_zero,List.set_cons_succ] using
      RepairedReader.evcon_save_predicate s' f (runtimeWord (mapPtr tau predicate)) (by simp [f,RepairedReader.evconTestFrame])
  have refetch:=RepairedReader.evcon_refetch_correct env.toEvaluatorRuntime actualMiddle (fuel-(1+predicateCost)) namedMiddle.finish
    (steps+BitVec.ofNat 32 (1+predicateCost)) (BitVec.ofNat 32 actualMiddle.cache.toNat) pending'
    (BitVec.ofNat 32 bounds.scratch) hits' s' m' (mapPtr sigma clauses) (mapPtr sigma environment)
    (mapPtr sigma oldClause) (mapPtr sigma test) (mapPtr tau predicate) (mapPtr tau clause) (mapPtr tau tail)
    predState.runtime predState.memory actualCurrent
  have continued : ReduceTrans (s',f,[const32 (runtimeWord (mapPtr tau predicate))]++toEList RepairedReader.evconAfterTest)
      (s',ready,toEList (RepairedReader.evconSelect++RepairedReader.evconSelected)) := by
    simpa only [ReduceTrans,ReduceTuple,RepairedReader.evcon_after_test_exact,toEList,List.map_append,List.map_cons,List.map_nil,
      List.cons_append,List.nil_append,List.append_assoc,saved,ready] using
      (FromMathlib.Relation.ReflTransGen.tail .refl
        (reduce_append save (toEList (RepairedReader.evconRefetch++RepairedReader.evconSelect++RepairedReader.evconSelected)))).trans
      (reduceTrans_append refetch (toEList (RepairedReader.evconSelect++RepairedReader.evconSelected)))
  obtain ⟨continueActions,continueRun,_⟩:=browser_run_of_reduceTrans continued b w'
  have body:=browser_run_trans (browser_run_append predRun (toEList RepairedReader.evconAfterTest)) continueRun
  have full:=browser_run_trans entryRun (browser_run_native (browser_run_label body 1 []) caller 1)
  exact ⟨actualMiddle,tau,pairedMiddle,savedMap,_,s',m',w',pending',hits',dynamic',full,
    predState,laterInputs,predEncoded,growth,predEffects⟩

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evaluation_evcon_predicate
