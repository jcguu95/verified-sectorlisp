import SectorLispWasm.RepairedEvaluatorRuntime
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedRecordUniformBase
import SectorLispWasm.RepairedRecordEvaluationResources
import SectorLispWasm.RepairedEvaluationSimulation

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- The resolve branch consumes the SAME uniform child simulation used by the
shared source induction. Actual lookup, child inputs, labels, source result/state,
exact counters, names/memory, growth and ordered I/O are all constructed.
The uniform child hypothesis remains an induction duty, not an assumed particular run. -/
theorem record_evaluation_resolve_simulation (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings) (before after : SourceNames)
    (st out : AssemblyLisp.EvalState) (symbol : Nat) (arguments environment resolved result : Ptr)
    (events : List X86.BiosEvent) (lookupCost childCost : Nat) (ceiling : EvaluationCeiling)
    (source : AssocCost st.data.heap (.atom symbol) environment resolved lookupCost)
    (kind : AssemblyLisp.builtinKind symbol=.resolve) (encoded : Encodable (.atom symbol))
    (child : RecordEvaluationSimulation env bounds b st out before after result events childCost ceiling
      (applyCall resolved arguments environment)) :
    RecordEvaluationSimulation env bounds b st out before after result events (1+lookupCost+childCost) ceiling
      (applyCall (.atom symbol) arguments environment) := by
  intro fuel steps pending hits s m caller w dynamic inputs
  let used:=1+lookupCost
  let f:=applyResolveFrame env.inst symbol arguments environment
  let rest:=toEList applyAfterResolve
  obtain ⟨prefixActions,sChild,wChild,prefixRun,returned,resolvedEncoded,silent,sameMemory,frame⟩:=
    apply_resolve_lookup env st symbol arguments environment resolved lookupCost source fuel before.finish steps
      (BitVec.ofNat 32 st.cache.toNat) pending (BitVec.ofNat 32 bounds.scratch) hits s caller m b w
      inputs.state.runtime inputs.state.memory encoded kind (by have enough:=inputs.enough; omega) inputs.instanceEq
  have childState : RecordEvaluationState env bounds st before (fuel-used) (steps+BitVec.ofNat 32 used)
      pending hits sChild m dynamic :=
    ⟨returned,inputs.state.memory,inputs.state.nameMemory,inputs.state.pages,inputs.state.records,inputs.state.fields⟩
  have childInputs:=inputs.afterSilent childState silent (childCost:=childCost) (by dsimp [used]; omega) (childCaller:=f) rfl
  obtain ⟨childActions,sFinal,mFinal,wFinal,pendingFinal,hitsFinal,dynamicFinal,
      childRun,finalState,heapBound,atomBound,resultEncoded,growth,effects,inputFinal⟩:=
    child (fuel-used) (steps+BitVec.ofNat 32 used) pending hits sChild m f wChild dynamic childInputs
  have wrapped:=browser_run_native (browser_run_label
    (browser_run_append (browser_run_label (browser_run_append childRun [.basic .return_]) 0 []) rest) 1 []) caller 1
  have returnedRun:=BrowserRun.tail (browser_run_trans prefixRun wrapped)
    (.internal (copy_atom_return sFinal caller f (runtimeWord result) rest))
  have fuelEq : fuel-used-childCost=fuel-(1+lookupCost+childCost) := by dsimp [used]; omega
  have stepsEq : steps+BitVec.ofNat 32 used+BitVec.ofNat 32 childCost=
      steps+BitVec.ofNat 32 (1+lookupCost+childCost) := by
    rw [BitVec.add_assoc,←BitVec.ofNat_add]
  rw [fuelEq,stepsEq] at finalState
  have fullEffects : EvaluationEffects w wFinal events := by
    simpa only [List.nil_append] using silent.trans effects
  exact ⟨_,sFinal,mFinal,wFinal,pendingFinal,hitsFinal,dynamicFinal,returnedRun,
    finalState,heapBound,atomBound,resultEncoded,growth,fullEffects,inputFinal⟩

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.record_evaluation_resolve_simulation
