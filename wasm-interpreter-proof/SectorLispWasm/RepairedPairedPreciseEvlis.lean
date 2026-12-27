import SectorLispWasm.RepairedExactEvaluationPrefix
import SectorLispWasm.RepairedPairedEvlis
import SectorLispWasm.RepairedExactEvaluationInputs
import SectorLispWasm.RepairedPairedEvaluationSimulation
import SectorLispWasm.RepairedPairedEvlisNative
import SectorLispWasm.RepairedRawEvaluationResources

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm

/-- Evlis consumes two uniform heap-relating IHs. The tail/environment are
saved before head Eval; the head is saved before tail Evlis. Actual native17,
alloc12 and caller return are constructed, with full post-state and ordered I/O.
Source trace, old-pointer/frontier and capacity duties remain explicit; this
compositional step is not a proof of the complete all18 mutual theorem. -/
theorem paired_precise_evaluation_evlis_cons (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (before middle after : SourceNames) (st stHead stTail : AssemblyLisp.EvalState)
    (arguments expression savedTail environment head tail : Ptr) (headEvents tailEvents : List X86.BiosEvent)
    (headCost tailCost : Nat) (ceiling : EvaluationCeiling)
    (different : arguments≠.atom 0) (found : AssemblyLisp.fetch st arguments=some (expression,savedTail))
    (oldTail : OldPtr st.data.next savedTail) (oldEnvironment : OldPtr st.data.next environment)
    (oldHead : OldPtr stHead.data.next head) (frontier : st.data.next≤stHead.data.next)
    (headTrace : SourceTraceEffects st stHead headEvents)
    (allocationBound : stTail.data.next+1≤ceiling.heap)
    (headIH : PairedPreciseEvaluationSimulation env bounds b st stHead before middle head headEvents headCost ceiling
      (fun sigma => RepairedReader.evaluationCall 22 (mapPtr sigma expression) (mapPtr sigma environment)))
    (tailIH : PairedPreciseEvaluationSimulation env bounds b stHead stTail middle after tail tailEvents tailCost ceiling
      (fun sigma => RepairedReader.evaluationCall 17 (mapPtr sigma savedTail) (mapPtr sigma environment))) :
    PairedPreciseEvaluationSimulation env bounds b st (AssemblyLisp.alloc stTail head tail) before after (.cell stTail.data.next)
      (headEvents++tailEvents) (2+headCost+tailCost) ceiling
      (fun sigma => RepairedReader.evaluationCall 17 (mapPtr sigma arguments) (mapPtr sigma environment)) := by
  intro actual sigma fuel steps pending hits s m caller w dynamic paired inputs
  let s1:=scanTickStore env.toScanRuntime s fuel steps
  let f:=evlisSavedFrame env.inst (mapPtr sigma arguments) (mapPtr sigma environment)
    (mapPtr sigma expression) (mapPtr sigma savedTail)
  let used:=1+headCost
  have positive : 0<fuel := by have enough:=inputs.enough; omega
  have tickState : RawRecordEvaluationState env bounds actual before (fuel-1) (steps+1) pending hits s1 m dynamic :=
    ⟨inputs.state.runtime.afterTick positive,inputs.state.memory,inputs.state.nameMemory,inputs.state.pages,inputs.state.records,inputs.state.fields⟩
  have headBase:=inputs.tracePrefix (ceilingCost:=1+headCost) (by omega)
  have headInputs:=headBase.afterSilent tickState (EvaluationEffects.hit w 6)
    (used:=1) (childCost:=headCost) (by omega) (childCaller:=f) rfl
  obtain ⟨actualHead,sigmaHead,pairedHead,savedHeadMap,headActions,sHead,mHead,wHead,
      headPending,headHits,headDynamic,headRun,headState,headHeap,headAtoms,headEncoded,
      headGrowth,headEffects,headInput⟩:=
    headIH actual sigma (fuel-1) (steps+1) pending hits s1 m f (hitWorld w 6) dynamic paired headInputs
  let f4:=setLocalFrame f 4 (.int32 (runtimeWord (mapPtr sigmaHead head)))
  have headActual : EvaluationEffects w wHead headEvents := by
    simpa only [List.nil_append] using (EvaluationEffects.hit w 6).trans headEffects
  have fuelHead : fuel-1-headCost=fuel-used := by dsimp [used]; omega
  have stepsHead : steps+1+BitVec.ofNat 32 headCost=steps+BitVec.ofNat 32 used := by
    rw [BitVec.add_assoc,show (1:I32)=BitVec.ofNat 32 1 from rfl,←BitVec.ofNat_add]
  rw [fuelHead,stepsHead] at headState
  have tailInputs:=inputs.afterPrefix (paired.trace pairedHead headTrace) headActual headState headHeap headAtoms headGrowth
    (used:=used) (childCost:=tailCost) (by dsimp [used]; omega) (childCaller:=f4) rfl
  obtain ⟨actualTail,sigmaTail,pairedTail,savedTailMap,tailActions,sTail,mTail,wTail,
      tailPending,tailHits,tailDynamic,tailRun,tailState,tailHeap,tailAtoms,tailEncoded,
      tailGrowth,tailEffects,tailInput⟩:=
    tailIH actualHead sigmaHead (fuel-used) (steps+BitVec.ofNat 32 used) headPending headHits
      sHead mHead f4 wHead headDynamic pairedHead tailInputs
  have tailSaved := saved_pair_pointer savedHeadMap oldTail
  have environmentSaved := saved_pair_pointer savedHeadMap oldEnvironment
  simp only [tailSaved,environmentSaved] at tailRun
  have tailFuel : 0<fuel-used-tailCost := by have enough:=inputs.enough; dsimp [used]; omega
  have actualAllocationBound : actualTail.data.next+1≤ceiling.heap := by
    rw [←pairedTail.heap.nextEq];exact allocationBound
  have room : actualTail.data.next<env.heapLimit := by have cap:=inputs.heapSpace; omega
  have actualFound:=paired_original_fetch paired.heap paired.included paired.atoms inputs.state found
  have actualDifferent : mapPtr sigma arguments≠.atom 0 := by
    cases arguments with
    | atom symbol => simpa only [mapPtr,Ptr.atom.injEq] using different
    | cell address =>
      change Ptr.cell (sigma address)≠Ptr.atom 0
      intro impossible
      cases impossible
  obtain ⟨actions,run,returned,memory,names,pages,allocGrowth,encodedResult⟩:=
    evlis_native_cons_composition env bounds b actual actualTail s sHead sTail m mTail caller w wHead wTail
      (mapPtr sigma arguments) (mapPtr sigma environment) (mapPtr sigma expression) (mapPtr sigma savedTail)
      (mapPtr sigmaHead head) (mapPtr sigmaTail tail) fuel before.finish (fuel-used-tailCost) after.finish
      steps (BitVec.ofNat 32 actual.cache.toNat) pending (BitVec.ofNat 32 bounds.scratch) hits
      (steps+BitVec.ofNat 32 used+BitVec.ofNat 32 tailCost) (BitVec.ofNat 32 actualTail.cache.toNat) tailPending tailHits
      headActions tailActions inputs.state.runtime inputs.state.memory positive inputs.instanceEq
      actualDifferent actualFound headRun tailRun tailDynamic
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
  have finalState : RawRecordEvaluationState env bounds
      (AssemblyLisp.alloc actualTail (mapPtr sigmaHead head) (mapPtr sigmaTail tail)) after
      (fuel-(2+headCost+tailCost)) (steps+BitVec.ofNat 32 (2+headCost+tailCost))
      tailPending tailHits _ _ tailDynamic :=
    ⟨returned,memory,names,pages,tailState.records,tailState.fields⟩
  obtain ⟨finalPair,root⟩:=pairedTail.alloc savedTailMap oldHead
  have saved := saved_pair_map_trans savedHeadMap (saved_pair_map_mono frontier savedTailMap)
  refine ⟨_,sigmaTail,finalPair,saved,?_⟩
  rw [root]
  exact ⟨actions,_,_,wTail,tailPending,tailHits,tailDynamic,run,finalState,actualAllocationBound,tailAtoms,
    encodedResult,Nat.le_trans (Nat.le_trans headGrowth tailGrowth) allocGrowth,headActual.trans tailEffects,tailInput⟩

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evaluation_evlis_cons
