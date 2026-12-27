import SectorLispWasm.RepairedPairedResolve
import SectorLispWasm.RepairedExactEvaluationPrefix
import SectorLispWasm.RepairedEvaluatorRuntime
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedRawUniformBase
import SectorLispWasm.RepairedRawEvaluationResources
import SectorLispWasm.RepairedPairedEvaluationSimulation

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm

/-- Transport original finite resolve lookup through the current heap pairing,
then consume the same uniform heap-relating child IH and return through the real
caller. Full final pairing/map, raw state/counters and observations are retained;
no future target state/run is an input. This remains a mutual-induction step. -/
theorem paired_precise_evaluation_resolve (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings) (before after : SourceNames)
    (st out : AssemblyLisp.EvalState) (symbol : Nat) (arguments environment resolved result : Ptr)
    (events : List X86.BiosEvent) (lookupCost childCost : Nat) (ceiling : EvaluationCeiling)
    (source : AssocCost st.data.heap (.atom symbol) environment resolved lookupCost)
    (kind : AssemblyLisp.builtinKind symbol=.resolve) (encoded : Encodable (.atom symbol))
    (child : PairedPreciseEvaluationSimulation env bounds b st out before after result events childCost ceiling
      (fun sigma => RepairedReader.applyCall (mapPtr sigma resolved) (mapPtr sigma arguments) (mapPtr sigma environment))) :
    PairedPreciseEvaluationSimulation env bounds b st out before after result events (1+lookupCost+childCost) ceiling
      (fun sigma => RepairedReader.applyCall (.atom symbol) (mapPtr sigma arguments) (mapPtr sigma environment)) := by
  intro actual sigma fuel steps pending hits s m caller w dynamic paired inputs
  let used:=1+lookupCost
  let f:=applyResolveFrame env.inst symbol (mapPtr sigma arguments) (mapPtr sigma environment)
  let rest:=toEList applyAfterResolve
  have actualLookup:=heap_pairing_assoc paired.heap source
  obtain ⟨prefixActions,sChild,wChild,prefixRun,returned,resolvedEncoded,silent,sameMemory,frame⟩:=
    RepairedReader.apply_resolve_lookup env actual symbol (mapPtr sigma arguments) (mapPtr sigma environment)
      (mapPtr sigma resolved) lookupCost (by simpa only [mapPtr] using actualLookup) fuel before.finish steps
      (BitVec.ofNat 32 actual.cache.toNat) pending (BitVec.ofNat 32 bounds.scratch) hits s caller m b w
      inputs.state.runtime inputs.state.memory encoded kind (by have enough:=inputs.enough; omega) inputs.instanceEq
  have childState : RawRecordEvaluationState env bounds actual before (fuel-used) (steps+BitVec.ofNat 32 used)
      pending hits sChild m dynamic :=
    ⟨returned,inputs.state.memory,inputs.state.nameMemory,inputs.state.pages,inputs.state.records,inputs.state.fields⟩
  have childInputs:=inputs.afterSilent childState silent (childCost:=childCost) (by dsimp [used]; omega) (childCaller:=f) rfl
  obtain ⟨actualFinal,tau,pairedFinal,saved,childActions,sFinal,mFinal,wFinal,pendingFinal,hitsFinal,dynamicFinal,
      childRun,finalState,heapBound,atomBound,resultEncoded,growth,effects,inputFinal⟩:=
    child actual sigma (fuel-used) (steps+BitVec.ofNat 32 used) pending hits sChild m f wChild dynamic paired childInputs
  have wrapped:=browser_run_native (browser_run_label
    (browser_run_append (browser_run_label (browser_run_append childRun [.basic .return_]) 0 []) rest) 1 []) caller 1
  have returnedRun:=BrowserRun.tail (browser_run_trans prefixRun wrapped)
    (.internal (copy_atom_return sFinal caller f (runtimeWord (mapPtr tau result)) rest))
  have fuelEq : fuel-used-childCost=fuel-(1+lookupCost+childCost) := by dsimp [used]; omega
  have stepsEq : steps+BitVec.ofNat 32 used+BitVec.ofNat 32 childCost=
      steps+BitVec.ofNat 32 (1+lookupCost+childCost) := by
    rw [BitVec.add_assoc,←BitVec.ofNat_add]
  rw [fuelEq,stepsEq] at finalState
  have fullEffects : EvaluationEffects w wFinal events := by
    simpa only [List.nil_append] using silent.trans effects
  refine ⟨actualFinal,tau,pairedFinal,saved,?_⟩
  exact ⟨_,sFinal,mFinal,wFinal,pendingFinal,hitsFinal,dynamicFinal,returnedRun,
    finalState,heapBound,atomBound,resultEncoded,growth,fullEffects,inputFinal⟩

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evaluation_resolve
