import SectorLispWasm.RepairedEvlisComposition
import SectorLispWasm.RepairedEvaluatorRuntime
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedRecordEvaluationPrefix
import SectorLispWasm.RepairedRecordUniformBase
import SectorLispWasm.RepairedRecordEvaluationResources
import SectorLispWasm.RepairedRecordNamedSourceProperties

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- Evlis cons consumes the SAME two uniform child IHs. The tail is saved BEFORE
head Eval. Source/actual prefix effects derive every tail input; actual alloc12 and
caller return are constructed independently. The source allocation ceiling remains
explicit until the complete capacity certificate is supplied. -/
theorem record_evaluation_evlis_cons (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (metadata : PrimitiveSourceMetadata) (before middle after : SourceNames) (st stHead stTail : AssemblyLisp.EvalState)
    (arguments expression savedTail environment head tail : Ptr) (headEvents tailEvents : List X86.BiosEvent)
    (headCost tailCost : Nat) (ceiling : EvaluationCeiling)
    (different : arguments≠.atom 0) (found : AssemblyLisp.fetch st arguments=some (expression,savedTail))
    (headSource : RecordNamedEvalCost metadata st expression environment stHead head headEvents headCost before middle)
    (tailSource : RecordNamedEvlisCost metadata stHead savedTail environment stTail tail tailEvents tailCost middle after)
    (allocationBound : stTail.data.next+1≤ceiling.heap)
    (headIH : RecordEvaluationSimulation env bounds b st stHead before middle head headEvents headCost ceiling
      (evaluationCall 22 expression environment))
    (tailIH : RecordEvaluationSimulation env bounds b stHead stTail middle after tail tailEvents tailCost ceiling
      (evaluationCall 17 savedTail environment)) :
    RecordEvaluationSimulation env bounds b st (AssemblyLisp.alloc stTail head tail) before after (.cell stTail.data.next)
      (headEvents++tailEvents) (2+headCost+tailCost) ceiling (evaluationCall 17 arguments environment) := by
  intro fuel steps pending hits s m caller w dynamic inputs
  let s1:=scanTickStore env.toScanRuntime s fuel steps
  let f:=evlisSavedFrame env.inst arguments environment expression savedTail
  let f4:=setLocalFrame f 4 (.int32 (runtimeWord head))
  let used:=1+headCost
  have positive : 0<fuel := by have enough:=inputs.enough; omega
  have tickState : RecordEvaluationState env bounds st before (fuel-1) (steps+1) pending hits s1 m dynamic :=
    ⟨inputs.state.runtime.afterTick positive,inputs.state.memory,inputs.state.nameMemory,inputs.state.pages,inputs.state.records,inputs.state.fields⟩
  have headBase:=inputs.tracePrefix (ceilingCost:=1+headCost) (by omega)
  have headInputs:=headBase.afterSilent tickState (EvaluationEffects.hit w 6)
    (used:=1) (childCost:=headCost) (by omega) (childCaller:=f) rfl
  obtain ⟨headActions,sHead,mHead,wHead,headPending,headHits,headDynamic,headRun,
      headState,headHeap,headAtoms,headEncoded,headGrowth,headEffects,headInput⟩:=
    headIH (fuel-1) (steps+1) pending hits s1 m f (hitWorld w 6) dynamic headInputs
  have headActual : EvaluationEffects w wHead headEvents := by
    simpa only [List.nil_append] using (EvaluationEffects.hit w 6).trans headEffects
  have fuelHead : fuel-1-headCost=fuel-used := by dsimp [used]; omega
  have stepsHead : steps+1+BitVec.ofNat 32 headCost=steps+BitVec.ofNat 32 used := by
    rw [BitVec.add_assoc,show (1:I32)=BitVec.ofNat 32 1 from rfl,←BitVec.ofNat_add]
  rw [fuelHead,stepsHead] at headState
  have headTrace:=record_named_eval_source_trace headSource
  have tailInputs:=inputs.afterPrefix headTrace headActual headState headHeap headAtoms headGrowth
    (used:=used) (childCost:=tailCost) (by dsimp [used]; omega) (childCaller:=f4) rfl
  obtain ⟨tailActions,sTail,mTail,wTail,tailPending,tailHits,tailDynamic,tailRun,
      tailState,tailHeap,tailAtoms,tailEncoded,tailGrowth,tailEffects,tailInput⟩:=
    tailIH (fuel-used) (steps+BitVec.ofNat 32 used) headPending headHits sHead mHead f4 wHead headDynamic tailInputs
  have tailFuel : 0<fuel-used-tailCost := by have enough:=inputs.enough; dsimp [used]; omega
  have room : stTail.data.next<env.heapLimit := by have cap:=inputs.heapSpace; omega
  obtain ⟨_,actions,run,returned,memory,names,pages,allocGrowth,encodedResult⟩:=
    evlis_cons_composition env (recordPrimitiveEffects metadata) bounds b st stHead stTail s sHead sTail m mTail caller w wHead wTail
      arguments environment expression savedTail head tail fuel before.finish (fuel-used-tailCost) after.finish
      steps (BitVec.ofNat 32 st.cache.toNat) pending (BitVec.ofNat 32 bounds.scratch) hits
      (steps+BitVec.ofNat 32 used+BitVec.ofNat 32 tailCost) (BitVec.ofNat 32 stTail.cache.toNat) tailPending tailHits
      headActions tailActions headEvents tailEvents inputs.state.runtime inputs.state.memory positive inputs.instanceEq
      different found (record_named_eval_original headSource) (record_named_evlis_original tailSource) headRun tailRun tailDynamic
      tailState.runtime tailState.memory tailState.nameMemory tailState.pages tailFuel room inputs.limits.heapLayout
      headEncoded tailEncoded
  have fuelEq : fuel-used-tailCost-1=fuel-(2+headCost+tailCost) := by dsimp [used]; omega
  have stepsEq : steps+BitVec.ofNat 32 used+BitVec.ofNat 32 tailCost+1=
      steps+BitVec.ofNat 32 (2+headCost+tailCost) := by
    rw [BitVec.add_assoc,BitVec.add_assoc,show (1:I32)=BitVec.ofNat 32 1 from rfl,
      ←BitVec.ofNat_add,←BitVec.ofNat_add]
    congr 2
    dsimp [used]; omega
  rw [fuelEq,stepsEq] at returned
  have finalState : RecordEvaluationState env bounds (AssemblyLisp.alloc stTail head tail) after
      (fuel-(2+headCost+tailCost)) (steps+BitVec.ofNat 32 (2+headCost+tailCost))
      tailPending tailHits _ _ tailDynamic :=
    ⟨returned,memory,names,pages,tailState.records,tailState.fields⟩
  have finalEffects:=headActual.trans tailEffects
  exact ⟨actions,_,_,wTail,tailPending,tailHits,tailDynamic,run,finalState,allocationBound,tailAtoms,
    encodedResult,Nat.le_trans (Nat.le_trans headGrowth tailGrowth) allocGrowth,finalEffects,tailInput⟩

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.record_evaluation_evlis_cons
