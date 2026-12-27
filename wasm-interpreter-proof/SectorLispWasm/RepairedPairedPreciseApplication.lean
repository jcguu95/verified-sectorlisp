import SectorLispWasm.RepairedPairedApplication
import SectorLispWasm.RepairedExactEvaluationPrefix
import SectorLispWasm.RepairedPairedPreciseCollectionResult
import SectorLispWasm.RepairedRawEvaluationApplicationPrefix

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm

/-- Application20 consumes two SAME general heap-relating IHs and constructs
native16 from the actual GC-entry state and original mixed collection. Function
and environment are saved before Evlis; both child maps and the collector retain
that parent mark. All actual calls, final heap/root pairing, full raw counters,
growth and ordered observations are constructed. Source frontier/closure/peak
and trace duties remain explicit; no target GC state/run/copy is an input. -/
theorem paired_precise_evaluation_application (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (profile : RepairedReader.EvaluatorCopyProfile env) (maximum : profile.runtime.maxPages=bounds.maxPages)
    (address : Nat) (binding : profile.runtime.inst.funcs[16]?=some address)
    (closure : profile.runtime.funcs[address]?=some
      (.funcNative profile.runtime.inst (.tf [.i32,.i32] [.i32]) [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body))
    (before middle after : SourceNames) (st st1 st2 : AssemblyLisp.EvalState)
    (function arguments environment values result root : Ptr) (heap : Heap) (next : Nat)
    (first second : List X86.BiosEvent) (firstCost secondCost gcCost : Nat) (ceiling : EvaluationCeiling)
    (oldFunction : OldPtr st.data.next function) (oldEnvironment : OldPtr st.data.next environment)
    (frontier1 : st.data.next≤st1.data.next) (frontier2 : st.data.next≤st2.data.next)
    (firstSource : SourceTraceEffects st st1 first) (secondSource : SourceTraceEffects st1 st2 second)
    (collection : HeapCollectCost st.data.next st2.data.heap st2.data.next result heap next root gcCost)
    (closed : OldClosed st2.data.heap st.data.next)
    (peak : st2.data.next+(next-st.data.next)≤ceiling.heap)
    (firstIH : PairedPreciseEvaluationSimulation env bounds b st st1 before middle values first firstCost ceiling
      (fun sigma => RepairedReader.evaluationCall 17 (mapPtr sigma arguments) (mapPtr sigma environment)))
    (secondIH : PairedPreciseEvaluationSimulation env bounds b st1 st2 middle after result second secondCost ceiling
      (fun sigma => RepairedReader.applyCall (mapPtr sigma function) (mapPtr sigma values) (mapPtr sigma environment))) :
    PairedPreciseEvaluationSimulation env bounds b st (AssemblyLisp.collect st2 heap next) before after root (first++second)
      (firstCost+secondCost+gcCost) ceiling
      (fun sigma => RepairedReader.applicationCall (mapPtr sigma function) (mapPtr sigma arguments) (mapPtr sigma environment)) := by
  intro actual sigma fuel steps pending hits s m caller w dynamic paired inputs
  let f:=RepairedReader.applicationSavedFrame env.inst (mapPtr sigma function) (mapPtr sigma arguments)
    (mapPtr sigma environment) st.data.next
  let rest:=toEList ([.setLocal 5]++RepairedReader.applicationCollectCall)
  obtain ⟨_,entryRun⟩:=RepairedReader.application_evlis_prefix env actual fuel before.finish steps
    (BitVec.ofNat 32 actual.cache.toNat) pending (BitVec.ofNat 32 bounds.scratch) hits s m caller b w
    (mapPtr sigma function) (mapPtr sigma arguments) (mapPtr sigma environment) inputs.state.runtime inputs.instanceEq
  rw [←paired.heap.nextEq] at entryRun
  have firstState : RawRecordEvaluationState env bounds actual before (fuel-0) (steps+BitVec.ofNat 32 0)
      pending hits s m dynamic := by simpa using inputs.state
  have firstInputs:=((inputs.tracePrefix (ceilingCost:=firstCost) (by omega)).afterSilent firstState
    (EvaluationEffects.hit w 4) (used:=0) (childCost:=firstCost) (by omega) (childCaller:=f) rfl)
  simp only [Nat.sub_zero,BitVec.add_zero] at firstInputs
  obtain ⟨actual1,sigma1,paired1,saved1,_,s1,m1,w1,pending1,hits1,dynamic1,firstRun,state1,heap1,atoms1,
      encoded1,growth1,effects1,input1⟩:=
    firstIH actual sigma fuel steps pending hits s m f (hitWorld w 4) dynamic paired firstInputs
  let f4:=RepairedReader.applicationValuesFrame env.inst (mapPtr sigma function) (mapPtr sigma arguments)
    (mapPtr sigma environment) st.data.next (mapPtr sigma1 values)
  have actualFirst : EvaluationEffects w w1 first := by
    simpa only [List.nil_append] using (EvaluationEffects.hit w 4).trans effects1
  have secondParent:=inputs.afterPrefix (paired.trace paired1 firstSource)
    actualFirst state1 heap1 atoms1 growth1 (used:=firstCost) (childCost:=secondCost+gcCost)
    (by omega) (childCaller:=f4) rfl
  have secondState : RawRecordEvaluationState env bounds actual1 middle ((fuel-firstCost)-0)
      ((steps+BitVec.ofNat 32 firstCost)+BitVec.ofNat 32 0) pending1 hits1 s1 m1 dynamic1 := by
    simpa using state1
  have secondInputs:=secondParent.afterSilent secondState (EvaluationEffects.refl w1)
    (used:=0) (childCost:=secondCost) (by omega) (childCaller:=f4) rfl
  simp only [Nat.sub_zero,BitVec.add_zero] at secondInputs
  obtain ⟨actual2,sigma2,paired2,saved2,_,s2,m2,w2,pending2,hits2,dynamic2,secondRun,state2,heap2,atoms2,
      encoded2,growth2,effects2,input2⟩:=
    secondIH actual1 sigma1 (fuel-firstCost) (steps+BitVec.ofNat 32 firstCost)
      pending1 hits1 s1 m1 f4 w1 dynamic1 paired1 secondInputs
  have functionSaved:=saved_pair_pointer saved1 oldFunction
  have environmentSaved:=saved_pair_pointer saved1 oldEnvironment
  simp only [functionSaved,environmentSaved] at secondRun
  let f5:=setLocalFrame f4 5 (.int32 (runtimeWord (mapPtr sigma2 result)))
  have secondParent' : RawRecordExactEvaluationInputs env bounds actual1 (second++[]) (secondCost+gcCost) ceiling middle
      (fuel-firstCost) (steps+BitVec.ofNat 32 firstCost) pending1 hits1 s1 f4 m1 w1 dynamic1 := by
    simpa only [List.append_nil] using secondParent
  have gcInputs:=secondParent'.afterPrefix (paired1.trace paired2 secondSource)
    effects2 state2 heap2 atoms2 growth2 (used:=secondCost) (childCost:=gcCost)
    (by omega) (childCaller:=f5) rfl
  obtain ⟨_,saveValues,_⟩:=browser_run_of_reduceTrans
    (RepairedReader.application_apply_arguments env s1 (mapPtr sigma function) (mapPtr sigma arguments)
      (mapPtr sigma environment) (mapPtr sigma1 values) st.data.next) b w1
  obtain ⟨_,saveResult,_⟩:=browser_run_of_reduceTrans
    (RepairedReader.application_collect_arguments env s2 (mapPtr sigma function) (mapPtr sigma arguments)
      (mapPtr sigma environment) (mapPtr sigma1 values) (mapPtr sigma2 result) st.data.next) b w2
  have firstBody:=browser_run_trans (browser_run_append firstRun (toEList RepairedReader.applicationAfterEvlis)) saveValues
  have secondBody:=browser_run_trans (browser_run_append secondRun rest) saveResult
  have body:=browser_run_trans firstBody secondBody
  have prefixRun:=browser_run_trans entryRun (browser_run_native (browser_run_label body 1 []) caller 1)
  have saved:=saved_pair_map_trans saved1 (saved_pair_map_mono frontier1 saved2)
  have cut : ∀ index, sigma2 index<st.data.next ↔ index<st.data.next :=
    saved_pair_cut paired.heap.bijective.2 paired2.heap.bijective.1
      (heap_pairing_cut paired.heap (Nat.le_refl _)) saved
  obtain ⟨actualFinal,tau,pairedFinal,finalSaved,gcActions,sFinal,mFinal,wFinal,pendingFinal,hitsFinal,
      dynamicFinal,gcRun,finalState,heapBound,atomBound,rootEncoded,growthGc,effectsGc,inputFinal⟩:=
    paired_precise_collection_result profile maximum paired2 saved gcInputs cut frontier2 closed collection encoded2
      peak b address binding closure
  have returned:=browser_native_return b s2 sFinal caller f5 f5 w2 wFinal gcActions
    [const32 (BitVec.ofNat 32 st.data.next),const32 (runtimeWord (mapPtr sigma2 result)),.basic (.call 16)]
    (runtimeWord (mapPtr tau root)) gcRun
  have fuelEq : fuel-firstCost-secondCost-gcCost=fuel-(firstCost+secondCost+gcCost) := by omega
  have stepsEq : steps+BitVec.ofNat 32 firstCost+BitVec.ofNat 32 secondCost+BitVec.ofNat 32 gcCost=
      steps+BitVec.ofNat 32 (firstCost+secondCost+gcCost) := by
    rw [BitVec.add_assoc,←BitVec.ofNat_add,BitVec.add_assoc,←BitVec.ofNat_add]
    simp only [Nat.add_assoc]
  rw [fuelEq,stepsEq] at finalState
  have finalEffects : EvaluationEffects w wFinal (first++second) := by
    simpa only [List.append_nil] using (actualFirst.trans effects2).trans effectsGc
  refine ⟨actualFinal,tau,pairedFinal,finalSaved,?_⟩
  exact ⟨_,sFinal,mFinal,wFinal,pendingFinal,hitsFinal,dynamicFinal,browser_run_trans prefixRun returned,
    finalState,heapBound,atomBound,rootEncoded,Nat.le_trans (Nat.le_trans growth1 growth2) growthGc,finalEffects,inputFinal⟩

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evaluation_application
