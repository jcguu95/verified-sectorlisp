import SectorLispWasm.RepairedPairedEvcon

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm

/-- An address map changes cell addresses but never turns a non-NIL typed
pointer into NIL. No heap window or physical encoding identity is needed. -/
theorem paired_pointer_non_nil (sigma : Nat → Nat) {pointer : Ptr} (different : pointer≠.atom 0) :
    mapPtr sigma pointer≠.atom 0 := by
  cases pointer with
  | atom symbol => simpa only [mapPtr,Ptr.atom.injEq] using different
  | cell address =>
    change Ptr.cell (sigma address)≠Ptr.atom 0
    intro impossible
    cases impossible

/-- Selected Evcon consumes two SAME uniform heap-relating IHs. Actual CURRENT
clause/body fetches, hit7, Eval22 and caller return are constructed; saved entry
pointers and final maps remain paired. Original old-pointer/frontier/source trace
and current source-fetch duties remain explicit until full mutual discharge. -/
theorem paired_evaluation_evcon_selected (env : RepairedReader.CurrentEvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (before namedMiddle after : SourceNames)
    (st middle out : AssemblyLisp.EvalState)
    (clauses environment oldClause oldTail test payload predicate clause tail ignored bodyTail body bodyRest result : Ptr)
    (first second : List X86.BiosEvent) (predicateCost childCost : Nat) (ceiling : EvaluationCeiling)
    (node : AssemblyLisp.fetch st clauses=some (oldClause,oldTail))
    (found : AssemblyLisp.fetch st oldClause=some (test,payload))
    (oldClauses : OldPtr st.data.next clauses) (oldEnvironment : OldPtr st.data.next environment)
    (frontier : st.data.next≤middle.data.next)
    (predicateSource : SourceTraceEffects st middle first)
    (different : predicate≠.atom 0) (current : AssemblyLisp.fetch middle clauses=some (clause,tail))
    (clauseFound : AssemblyLisp.fetch middle clause=some (ignored,bodyTail))
    (bodyFound : AssemblyLisp.fetch middle bodyTail=some (body,bodyRest))
    (predicateIH : PairedEvaluationSimulation env.toEvaluatorRuntime bounds b st middle before namedMiddle predicate first predicateCost ceiling
      (fun sigma => RepairedReader.evaluationCall 22 (mapPtr sigma test) (mapPtr sigma environment)))
    (bodyIH : PairedEvaluationSimulation env.toEvaluatorRuntime bounds b middle out namedMiddle after result second childCost ceiling
      (fun sigma => RepairedReader.evaluationCall 22 (mapPtr sigma body) (mapPtr sigma environment))) :
    PairedEvaluationSimulation env.toEvaluatorRuntime bounds b st out before after result (first++second)
      (1+predicateCost+childCost) ceiling
      (fun sigma => RepairedReader.evaluationCall 18 (mapPtr sigma clauses) (mapPtr sigma environment)) := by
  intro actual sigma fuel steps pending hits s m caller w dynamic paired inputs
  obtain ⟨actualMiddle,tau,pairedMiddle,savedMap,_,s',m',w',pending',hits',dynamic',prefixRun,
      laterNamed,laterInputs,predEncoded,prefixGrowth,prefixEffects⟩:=
    paired_evaluation_evcon_predicate env bounds b before namedMiddle st middle actual sigma clauses environment
      oldClause oldTail test payload predicate clause tail first second predicateCost childCost ceiling
      node found oldClauses predicateSource current predicateIH fuel steps pending hits s m caller w dynamic paired inputs
  let f:=RepairedReader.evconRefetchFrame env.inst (mapPtr sigma clauses) (mapPtr sigma environment)
    (mapPtr tau clause) (mapPtr sigma test) (mapPtr tau predicate) (mapPtr tau tail)
  have nonzero : runtimeWord (mapPtr tau predicate)≠(0:I32) := by
    intro zero
    exact paired_pointer_non_nil tau different
      (runtimeWord_injective predEncoded (by change 0<32768; decide) zero)
  have select:=RepairedReader.evcon_predicate_nonzero s' f (runtimeWord (mapPtr tau predicate))
    (by simp [f,RepairedReader.evconRefetchFrame]) nonzero
  obtain ⟨_,selectRun,_⟩:=browser_run_of_reduceTrans (reduceTrans_append select (toEList RepairedReader.evconSelected)) b w'
  have actualClause:=paired_original_fetch pairedMiddle.heap pairedMiddle.included pairedMiddle.atoms laterInputs.state clauseFound
  have actualBody:=paired_original_fetch pairedMiddle.heap pairedMiddle.included pairedMiddle.atoms laterInputs.state bodyFound
  obtain ⟨_,bodyPrefix⟩:=RepairedReader.evcon_selected_body_prefix env.toEvaluatorRuntime actualMiddle
    (fuel-(1+predicateCost)) namedMiddle.finish (steps+BitVec.ofNat 32 (1+predicateCost))
    (BitVec.ofNat 32 actualMiddle.cache.toNat) pending' (BitVec.ofNat 32 bounds.scratch) hits' s' m' b w'
    (mapPtr sigma clauses) (mapPtr sigma environment) (mapPtr tau clause) (mapPtr sigma test)
    (mapPtr tau predicate) (mapPtr tau tail) (mapPtr tau ignored) (mapPtr tau bodyTail)
    (mapPtr tau body) (mapPtr tau bodyRest)
    laterInputs.state.runtime laterInputs.state.memory actualClause actualBody
  obtain ⟨actualFinal,rho,pairedFinal,childSaved,_,sFinal,mFinal,wFinal,pendingFinal,hitsFinal,dynamicFinal,childRun,
      finalState,heapBound,atomBound,resultEncoded,childGrowth,childEffects,inputFinal⟩:=
    bodyIH actualMiddle tau (fuel-(1+predicateCost)) (steps+BitVec.ofNat 32 (1+predicateCost))
      pending' hits' s' m' f (hitWorld w' 7) dynamic' pairedMiddle (laterInputs.afterHit 7)
  have environmentSaved:=saved_pair_pointer savedMap oldEnvironment
  simp only [environmentSaved] at childRun
  have bodyRun:=browser_run_trans selectRun (browser_run_trans bodyPrefix childRun)
  have native:=browser_native_return b s' sFinal caller f f w' wFinal _
    (toEList (RepairedReader.evconSelect++RepairedReader.evconSelected)) (runtimeWord (mapPtr rho result)) (by
      simpa only [toEList,List.map_append] using bodyRun)
  have full:=browser_run_trans prefixRun native
  have fuelEq : fuel-(1+predicateCost)-childCost=fuel-(1+predicateCost+childCost) := by omega
  have stepsEq : steps+BitVec.ofNat 32 (1+predicateCost)+BitVec.ofNat 32 childCost=
      steps+BitVec.ofNat 32 (1+predicateCost+childCost) := by rw [BitVec.add_assoc,←BitVec.ofNat_add]
  rw [fuelEq,stepsEq] at finalState
  have fullEffects:=prefixEffects.trans ((EvaluationEffects.hit w' 7).trans childEffects)
  simp only [List.nil_append] at fullEffects
  have saved:=saved_pair_map_trans savedMap (saved_pair_map_mono frontier childSaved)
  refine ⟨actualFinal,rho,pairedFinal,saved,?_⟩
  exact ⟨_,sFinal,mFinal,wFinal,pendingFinal,hitsFinal,dynamicFinal,full,
    finalState,heapBound,atomBound,resultEncoded,Nat.le_trans prefixGrowth childGrowth,fullEffects,inputFinal⟩

/-- Skipped Evcon consumes two SAME heap-relating IHs, the actual CURRENT tail,
hit8, recursive18 and both early-return labels. The saved environment is restored
from map continuity, and final full pairing/state/observations are retained. -/
theorem paired_evaluation_evcon_skipped (env : RepairedReader.CurrentEvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (before namedMiddle after : SourceNames)
    (st middle out : AssemblyLisp.EvalState) (clauses environment oldClause oldTail test payload clause tail result : Ptr)
    (first second : List X86.BiosEvent) (predicateCost childCost : Nat) (ceiling : EvaluationCeiling)
    (node : AssemblyLisp.fetch st clauses=some (oldClause,oldTail))
    (found : AssemblyLisp.fetch st oldClause=some (test,payload))
    (oldClauses : OldPtr st.data.next clauses) (oldEnvironment : OldPtr st.data.next environment)
    (frontier : st.data.next≤middle.data.next)
    (predicateSource : SourceTraceEffects st middle first)
    (current : AssemblyLisp.fetch middle clauses=some (clause,tail))
    (predicateIH : PairedEvaluationSimulation env.toEvaluatorRuntime bounds b st middle before namedMiddle (.atom 0) first predicateCost ceiling
      (fun sigma => RepairedReader.evaluationCall 22 (mapPtr sigma test) (mapPtr sigma environment)))
    (tailIH : PairedEvaluationSimulation env.toEvaluatorRuntime bounds b middle out namedMiddle after result second childCost ceiling
      (fun sigma => RepairedReader.evaluationCall 18 (mapPtr sigma tail) (mapPtr sigma environment))) :
    PairedEvaluationSimulation env.toEvaluatorRuntime bounds b st out before after result (first++second)
      (1+predicateCost+childCost) ceiling
      (fun sigma => RepairedReader.evaluationCall 18 (mapPtr sigma clauses) (mapPtr sigma environment)) := by
  intro actual sigma fuel steps pending hits s m caller w dynamic paired inputs
  let rest:=toEList RepairedReader.evconSelected
  obtain ⟨actualMiddle,tau,pairedMiddle,savedMap,_,s',m',w',pending',hits',dynamic',prefixRun,
      laterNamed,laterInputs,_,prefixGrowth,prefixEffects⟩:=
    paired_evaluation_evcon_predicate env bounds b before namedMiddle st middle actual sigma clauses environment
      oldClause oldTail test payload (.atom 0) clause tail first second predicateCost childCost ceiling
      node found oldClauses predicateSource current predicateIH fuel steps pending hits s m caller w dynamic paired inputs
  let f:=RepairedReader.evconRefetchFrame env.inst (mapPtr sigma clauses) (mapPtr sigma environment)
    (mapPtr tau clause) (mapPtr sigma test) (.atom 0) (mapPtr tau tail)
  obtain ⟨_,skipPrefix⟩:=RepairedReader.evcon_skipped_call_prefix env.toEvaluatorRuntime s' caller b w'
    (mapPtr sigma clauses) (mapPtr sigma environment) (mapPtr tau clause) (mapPtr sigma test)
    (mapPtr tau tail) laterInputs.state.runtime.funcs
  obtain ⟨actualFinal,rho,pairedFinal,childSaved,_,sFinal,mFinal,wFinal,pendingFinal,hitsFinal,dynamicFinal,childRun,
      finalState,heapBound,atomBound,resultEncoded,childGrowth,childEffects,inputFinal⟩:=
    tailIH actualMiddle tau (fuel-(1+predicateCost)) (steps+BitVec.ofNat 32 (1+predicateCost))
      pending' hits' s' m' f (hitWorld w' 8) dynamic' pairedMiddle (laterInputs.afterHit 8)
  have environmentSaved:=saved_pair_pointer savedMap oldEnvironment
  simp only [environmentSaved] at childRun
  have wrapped:=browser_run_native (browser_run_label
    (browser_run_append (browser_run_label (browser_run_append childRun [.basic .return_]) 0 []) rest) 1 []) caller 1
  have full:=BrowserRun.tail (browser_run_trans prefixRun (browser_run_trans skipPrefix wrapped))
    (.internal (copy_atom_return sFinal caller f (runtimeWord (mapPtr rho result)) rest))
  have fuelEq : fuel-(1+predicateCost)-childCost=fuel-(1+predicateCost+childCost) := by omega
  have stepsEq : steps+BitVec.ofNat 32 (1+predicateCost)+BitVec.ofNat 32 childCost=
      steps+BitVec.ofNat 32 (1+predicateCost+childCost) := by rw [BitVec.add_assoc,←BitVec.ofNat_add]
  rw [fuelEq,stepsEq] at finalState
  have fullEffects:=prefixEffects.trans ((EvaluationEffects.hit w' 8).trans childEffects)
  simp only [List.nil_append] at fullEffects
  have saved:=saved_pair_map_trans savedMap (saved_pair_map_mono frontier childSaved)
  refine ⟨actualFinal,rho,pairedFinal,saved,?_⟩
  exact ⟨_,sFinal,mFinal,wFinal,pendingFinal,hitsFinal,dynamicFinal,full,
    finalState,heapBound,atomBound,resultEncoded,Nat.le_trans prefixGrowth childGrowth,fullEffects,inputFinal⟩

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_pointer_non_nil
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_evaluation_evcon_selected
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_evaluation_evcon_skipped
