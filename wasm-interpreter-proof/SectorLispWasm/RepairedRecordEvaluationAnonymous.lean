import SectorLispWasm.RepairedEvaluatorRuntime
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedRecordUniformBase
import SectorLispWasm.RepairedRecordEvaluationResources
import SectorLispWasm.RepairedEvaluationSimulation

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- Anonymous Apply consumes the SAME uniform Eval induction hypothesis. All
Pairlis recursion/allocations, child state/resources and CURRENT body fetches are
constructed first. The intermediate source heap ceiling is explicit, awaiting the
complete source-capacity certificate; no child run or future machine state is assumed. -/
theorem record_evaluation_anonymous_simulation (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings) (before after : SourceNames)
    (st out : AssemblyLisp.EvalState) (bindingOut : Lisp.State) (address : Nat)
    (arguments environment tag functionTail parameters savedBodyTail extended ignored bodyTail body bodyRest result : Ptr)
    (events : List X86.BiosEvent) (bindingCost childCost : Nat) (ceiling : EvaluationCeiling)
    (found : AssemblyLisp.fetch st (.cell address)=some (tag,functionTail))
    (tailFound : AssemblyLisp.fetch st functionTail=some (parameters,savedBodyTail))
    (binding : PairlisCost st.data parameters arguments environment bindingOut extended bindingCost)
    (current : AssemblyLisp.fetch {st with data:=bindingOut} functionTail=some (ignored,bodyTail))
    (bodyFound : AssemblyLisp.fetch {st with data:=bindingOut} bodyTail=some (body,bodyRest))
    (bindingBound : bindingOut.next≤ceiling.heap) (encoded : Encodable environment)
    (child : RecordEvaluationSimulation env bounds b {st with data:=bindingOut} out before after result events childCost ceiling
      (evaluationCall 22 body extended)) :
    RecordEvaluationSimulation env bounds b st out before after result events (1+bindingCost+childCost) ceiling
      (applyCall (.cell address) arguments environment) := by
  intro fuel steps pending hits s m caller w dynamic inputs
  let used:=1+bindingCost
  let f:=applyAnonymousBoundFrame env.inst address arguments environment functionTail parameters extended
  let rest:=toEList applyAfterAnonymous
  obtain ⟨prefixActions,sChild,mChild,wChild,prefixRun,returned,represented,bodyEncoded,extendedEncoded,
      childNames,childPages,prefixGrowth,silent,frame,bytes⟩:=
    apply_anonymous_binding env bounds st bindingOut address arguments environment tag functionTail parameters
      savedBodyTail extended ignored bodyTail body bodyRest bindingCost found tailFound binding current bodyFound
      fuel before.finish steps (BitVec.ofNat 32 st.cache.toNat) pending hits s m caller b w dynamic
      inputs.state.runtime inputs.state.memory inputs.state.nameMemory inputs.state.pages inputs.limits.heapLayout
      (Nat.le_trans bindingBound inputs.heapSpace) encoded (by have enough:=inputs.enough; omega) inputs.instanceEq
  have childState : RecordEvaluationState env bounds {st with data:=bindingOut} before (fuel-used)
      (steps+BitVec.ofNat 32 used) pending hits sChild mChild dynamic :=
    ⟨returned,represented,childNames,childPages,inputs.state.records,inputs.state.fields⟩
  have output : wChild.output=w.output := by simpa using silent.output
  have eventsEq : wChild.events=w.events := by simpa using silent.events
  have childInputs : RecordEvaluationInputs env bounds {st with data:=bindingOut} events childCost ceiling before
      (fuel-used) (steps+BitVec.ofNat 32 used) pending hits sChild f mChild wChild dynamic := by
    have enough:=inputs.enough
    refine ⟨childState,inputs.limits,bindingBound,inputs.heapSpace,inputs.atomBound,inputs.atomSpace,
      inputs.queueBound,by dsimp [used]; omega,rfl,
      silent.remainingInput inputs.input (by simp),inputs.valid,silent.mutations.trans inputs.noMutations,?_,?_⟩
    · rw [output]; exact inputs.outputRoom
    · rw [eventsEq]; exact inputs.eventRoom
  obtain ⟨childActions,sFinal,mFinal,wFinal,pendingFinal,hitsFinal,dynamicFinal,
      childRun,finalState,heapBound,atomBound,resultEncoded,childGrowth,effects,inputFinal⟩:=
    child (fuel-used) (steps+BitVec.ofNat 32 used) pending hits sChild mChild f wChild dynamic childInputs
  have wrapped:=browser_run_native (browser_run_label
    (browser_run_append (browser_run_label (browser_run_append childRun [.basic .return_]) 0 []) rest) 1 []) caller 1
  have returnedRun:=BrowserRun.tail (browser_run_trans prefixRun wrapped)
    (.internal (copy_atom_return sFinal caller f (runtimeWord result) rest))
  have fuelEq : fuel-used-childCost=fuel-(1+bindingCost+childCost) := by dsimp [used]; omega
  have stepsEq : steps+BitVec.ofNat 32 used+BitVec.ofNat 32 childCost=
      steps+BitVec.ofNat 32 (1+bindingCost+childCost) := by
    rw [BitVec.add_assoc,←BitVec.ofNat_add]
  rw [fuelEq,stepsEq] at finalState
  have fullEffects : EvaluationEffects w wFinal events := by
    simpa only [List.nil_append] using silent.trans effects
  exact ⟨_,sFinal,mFinal,wFinal,pendingFinal,hitsFinal,dynamicFinal,returnedRun,
    finalState,heapBound,atomBound,resultEncoded,Nat.le_trans prefixGrowth childGrowth,fullEffects,inputFinal⟩

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.record_evaluation_anonymous_simulation
