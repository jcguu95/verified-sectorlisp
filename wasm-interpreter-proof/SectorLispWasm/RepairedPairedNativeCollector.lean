import SectorLispWasm.RepairedPairedCompaction
import SectorLispWasm.RepairedRawFiniteCollectorSimulation
import SectorLispWasm.RepairedRawEvaluationApplicationPrefix

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm

/-- The actual shared evaluator memory domain supplies heap freshness.
    No additional allocation, width or liveness invariant is assumed. -/
theorem raw_state_heap_fresh {env : RepairedReader.EvaluatorRuntime} {bounds : ScanBounds}
    {st : AssemblyLisp.EvalState} {names : SourceNames} {fuel : Nat}
    {steps pending hits : I32} {s : StoreRecord} {m : Memory} {dynamic : List (Nat × List X86.Byte)}
    (state : RawRecordEvaluationState env bounds st names fuel steps pending hits s m dynamic) :
    FreshFrom st.data.heap st.data.next := by
  intro address lower
  cases found : st.data.heap address with
  | none => rfl
  | some cell =>
    rcases cell with ⟨p,q⟩
    have below:=state.memory.domain address p q found
    omega

/-- Actual target freshness transfers back through the complete heap pairing.
    Future allocation addresses are fixed at the common current frontier. -/
theorem heap_pairing_source_fresh {left right : Lisp.State} {sigma : Nat → Nat}
    (paired : HeapPairing left right sigma) (fresh : FreshFrom right.heap right.next) :
    FreshFrom left.heap left.next := by
  intro address lower
  have empty:=fresh address (by rwa [←paired.nextEq])
  have fixed:=paired.future address lower
  exact (heap_pairing_empty paired address).mpr (by rwa [fixed])

/-- The original compacted frontier and actual copy lower bound determine its
    scratch peak. The final compacted ceiling alone is not a peak certificate. -/
theorem paired_collection_peak {heap : Heap} {next mark base sourceFuel : Nat}
    {src : Heap} {pointer : Ptr} {result : CopyResult} {sigma : Nat → Nat}
    (source : copy src mark sourceFuel src base pointer=some result)
    (paired : HeapPairing ⟨heap,next⟩
      ⟨C.compactHeap result.heap mark base (result.next-base),mark+(result.next-base)⟩ sigma) :
    result.next=base+(next-mark) := by
  have lower:=(raw_copy_source_ticks source).1
  have frontier : next=mark+(result.next-base) := paired.nextEq
  omega

/-- Complete actual native16 for EVERY finite original mixed collection over
    a paired source heap. The finite target copy is constructed, not assumed;
    actual RawInputs supply freshness. Its full BrowserRun, raw memory/state,
    exact fuel/steps, growth, ordered effects and remaining input are retained,
    with the complete original-output heap pairing and mapped return root.
    Saved-mark closure/cut, encoded mapped input and original scratch peak
    remain explicit. This does not replace the all18 child induction contract. -/
theorem raw_paired_collect_simulation {env : RepairedReader.EvaluatorRuntime} {bounds : ScanBounds}
    (profile : RepairedReader.EvaluatorCopyProfile env) (maximum : profile.runtime.maxPages=bounds.maxPages)
    {st : AssemblyLisp.EvalState} {src heap : Heap} {names : SourceNames} {ceiling : EvaluationCeiling}
    {fuel cost mark next : Nat} {pointer root : Ptr} {sigma : Nat → Nat}
    {steps pending hits : I32} {s : StoreRecord} {m : Memory} {caller : Frame}
    {w : HostWorld} {dynamic : List (Nat × List X86.Byte)}
    (inputs : RawRecordEvaluationInputs env bounds st [] cost ceiling names fuel steps pending hits s caller m w dynamic)
    (sourcePair : HeapPairing ⟨src,st.data.next⟩ st.data sigma)
    (cut : ∀ address, sigma address<mark ↔ address<mark)
    (order : mark≤st.data.next) (closed : OldClosed src mark)
    (source : HeapCollectCost mark src st.data.next pointer heap next root cost)
    (encoded : Encodable (mapPtr sigma pointer))
    (peak : st.data.next+(next-mark)≤ceiling.heap)
    (b : HostBindings) (address : Nat) (binding : profile.runtime.inst.funcs[16]?=some address)
    (closure : profile.runtime.funcs[address]?=some
      (.funcNative profile.runtime.inst (.tf [.i32,.i32] [.i32]) [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body)) :
    ∃ tau targetHeap actions s' m' w',
      BrowserRun b actions
        ⟨s,caller,[const32 (BitVec.ofNat 32 mark),const32 (runtimeWord (mapPtr sigma pointer)),.basic (.call 16)],w⟩
        ⟨s',caller,[const32 (runtimeWord (mapPtr tau root))],w'⟩ ∧
      RawRecordEvaluationState env bounds (AssemblyLisp.collect st targetHeap next) names
        (fuel-cost) (steps+BitVec.ofNat 32 cost) pending hits s' m' dynamic ∧
      HeapPairing ⟨heap,next⟩ ⟨targetHeap,next⟩ tau ∧ Encodable (mapPtr tau root) ∧
      next≤ceiling.heap ∧ names.finish≤ceiling.atoms ∧
      lengthMem m≤lengthMem m' ∧ EvaluationEffects w w' [] ∧ ScanInput w' st.world.keys := by
  have fresh:=heap_pairing_source_fresh sourcePair (raw_state_heap_fresh inputs.state)
  obtain ⟨sourceFuel,result,tau,copied,paired,rootEq,costEq⟩:=
    paired_heap_collect_finite_native sourcePair cut order closed fresh source
  have capacity : result.next≤ceiling.heap := by
    rw [paired_collection_peak copied paired]
    exact peak
  obtain ⟨actions,s',m',w',run,state,rootValid,growth,effects,input⟩:=
    raw_finite_collect_simulation profile maximum inputs copied costEq encoded order capacity b address binding closure
  have frontier : next=mark+(result.next-st.data.next) := paired.nextEq
  rw [←frontier] at state paired
  rw [←rootEq] at run rootValid
  have finalBound : next≤ceiling.heap := by
    have lower:=(raw_copy_source_ticks copied).1
    omega
  exact ⟨tau,_,actions,s',m',w',run,state,paired,rootValid,finalBound,inputs.atomBound,growth,effects,input⟩

/-- Complete actual application20, including both same-contract children,
    native16 and its true caller return. An arbitrary original mixed collection
    may start from a different paired heap and mapped child result. The entire
    original-output heap pairing is retained alongside actual raw state/fuel/
    steps/memory/effects/input. No finite copy, target state or collector IH is a
    premise. The two existing exact child contracts still require general all18
    integration; they are not claimed to cover arbitrary original PRINT aliases. -/
theorem raw_evaluation_application_paired_collected (env : RepairedReader.EvaluatorRuntime)
    (bounds : ScanBounds) (b : HostBindings)
    (profile : RepairedReader.EvaluatorCopyProfile env) (maximum : profile.runtime.maxPages=bounds.maxPages)
    (address : Nat) (binding : profile.runtime.inst.funcs[16]?=some address)
    (closure : profile.runtime.funcs[address]?=some
      (.funcNative profile.runtime.inst (.tf [.i32,.i32] [.i32]) [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body))
    (before middle after : SourceNames) (st st1 st2 : AssemblyLisp.EvalState)
    (function arguments environment values result originalResult originalRoot : Ptr)
    (src originalHeap : Heap) (next : Nat) (sigma : Nat → Nat)
    (first second : List X86.BiosEvent) (firstCost secondCost gcCost : Nat) (ceiling : EvaluationCeiling)
    (firstSource : SourceTraceEffects st st1 first) (secondSource : SourceTraceEffects st1 st2 second)
    (sourcePair : HeapPairing ⟨src,st2.data.next⟩ st2.data sigma)
    (cut : ∀ address, sigma address<st.data.next ↔ address<st.data.next)
    (resultEq : mapPtr sigma originalResult=result)
    (gcSource : HeapCollectCost st.data.next src st2.data.next originalResult originalHeap next originalRoot gcCost)
    (order : st.data.next≤st2.data.next) (closed : OldClosed src st.data.next)
    (peak : st2.data.next+(next-st.data.next)≤ceiling.heap)
    (firstIH : RawRecordEvaluationSimulation env bounds b st st1 before middle values first firstCost ceiling
      (RepairedReader.evaluationCall 17 arguments environment))
    (secondIH : RawRecordEvaluationSimulation env bounds b st1 st2 middle after result second secondCost ceiling
      (RepairedReader.applyCall function values environment))
    (fuel : Nat) (steps pending hits : I32) (s : StoreRecord) (m : Memory)
    (caller : Frame) (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (inputs : RawRecordEvaluationInputs env bounds st (first++second) (firstCost+secondCost+gcCost) ceiling
      before fuel steps pending hits s caller m w dynamic) :
    ∃ tau targetHeap actions s' m' w' pending' hits' dynamic',
      BrowserRun b actions
        ⟨s,caller,RepairedReader.applicationCall function arguments environment caller,w⟩
        ⟨s',caller,[const32 (runtimeWord (mapPtr tau originalRoot))],w'⟩ ∧
      RawRecordEvaluationState env bounds (AssemblyLisp.collect st2 targetHeap next) after
        (fuel-(firstCost+secondCost+gcCost)) (steps+BitVec.ofNat 32 (firstCost+secondCost+gcCost))
        pending' hits' s' m' dynamic' ∧
      HeapPairing ⟨originalHeap,next⟩ ⟨targetHeap,next⟩ tau ∧ Encodable (mapPtr tau originalRoot) ∧
      next≤ceiling.heap ∧ after.finish≤ceiling.atoms ∧ lengthMem m≤lengthMem m' ∧
      EvaluationEffects w w' (first++second) ∧ ScanInput w' st2.world.keys := by
  obtain ⟨prefixActs,s2,m2,w2,pending2,hits2,dynamic2,prefixRun,gcNamed,gcInputs,encoded,growth,effects12⟩:=
    raw_evaluation_application_prefix env bounds b before middle after st st1 st2
      function arguments environment values result first second firstCost secondCost gcCost ceiling
      firstSource secondSource firstIH secondIH fuel steps pending hits s m caller w dynamic inputs
  let f:=setLocalFrame (applicationValuesFrame env.inst function arguments environment st.data.next values)
    5 (.int32 (runtimeWord result))
  have mappedEncoded : Encodable (mapPtr sigma originalResult) := by rwa [resultEq]
  obtain ⟨tau,targetHeap,gcActs,sFinal,mFinal,wFinal,gcRun,finalState,paired,rootValid,heapBound,atomBound,growthGc,effectsGc,inputFinal⟩:=
    raw_paired_collect_simulation profile maximum gcInputs sourcePair cut order closed gcSource mappedEncoded
      peak b address binding closure
  rw [resultEq] at gcRun
  have returned:=browser_native_return b s2 sFinal caller f f w2 wFinal gcActs
    [const32 (BitVec.ofNat 32 st.data.next),const32 (runtimeWord result),.basic (.call 16)]
    (runtimeWord (mapPtr tau originalRoot)) gcRun
  have fuelEq : fuel-firstCost-secondCost-gcCost=fuel-(firstCost+secondCost+gcCost) := by omega
  have stepsEq : steps+BitVec.ofNat 32 firstCost+BitVec.ofNat 32 secondCost+BitVec.ofNat 32 gcCost=
      steps+BitVec.ofNat 32 (firstCost+secondCost+gcCost) := by
    rw [BitVec.add_assoc,←BitVec.ofNat_add,BitVec.add_assoc,←BitVec.ofNat_add]
    simp only [Nat.add_assoc]
  rw [fuelEq,stepsEq] at finalState
  have finalEffects : EvaluationEffects w wFinal (first++second) := by
    simpa only [List.append_nil] using effects12.trans effectsGc
  exact ⟨tau,targetHeap,_,sFinal,mFinal,wFinal,pending2,hits2,dynamic2,browser_run_trans prefixRun returned,
    finalState,paired,rootValid,heapBound,atomBound,Nat.le_trans growth growthGc,finalEffects,inputFinal⟩

/-- Complete actual ordinary Eval22/native21/application20/native16 with both
    caller returns. The arbitrary original post-collection heap/root is paired
    with the actual final state, exact fuel/steps and observations. The two
    existing exact child contracts and paired GC-entry duties remain explicit;
    the universal all18 relating induction is still open. -/
theorem raw_evaluation_ordinary_paired_collected (env : RepairedReader.EvaluatorRuntime)
    (bounds : ScanBounds) (b : HostBindings)
    (profile : RepairedReader.EvaluatorCopyProfile env) (maximum : profile.runtime.maxPages=bounds.maxPages)
    (address : Nat) (binding : profile.runtime.inst.funcs[16]?=some address)
    (closure : profile.runtime.funcs[address]?=some
      (.funcNative profile.runtime.inst (.tf [.i32,.i32] [.i32]) [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body))
    (before middle after : SourceNames) (st st1 st2 : AssemblyLisp.EvalState)
    (function arguments environment values result originalResult originalRoot : Ptr)
    (src originalHeap : Heap) (next : Nat) (sigma : Nat → Nat)
    (first second : List X86.BiosEvent) (firstCost secondCost gcCost : Nat) (ceiling : EvaluationCeiling)
    (firstSource : SourceTraceEffects st st1 first) (secondSource : SourceTraceEffects st1 st2 second)
    (sourcePair : HeapPairing ⟨src,st2.data.next⟩ st2.data sigma)
    (cut : ∀ address, sigma address<st.data.next ↔ address<st.data.next)
    (resultEq : mapPtr sigma originalResult=result)
    (gcSource : HeapCollectCost st.data.next src st2.data.next originalResult originalHeap next originalRoot gcCost)
    (order : st.data.next≤st2.data.next) (closed : OldClosed src st.data.next)
    (peak : st2.data.next+(next-st.data.next)≤ceiling.heap)
    (firstIH : RawRecordEvaluationSimulation env bounds b st st1 before middle values first firstCost ceiling
      (RepairedReader.evaluationCall 17 arguments environment))
    (secondIH : RawRecordEvaluationSimulation env bounds b st1 st2 middle after result second secondCost ceiling
      (RepairedReader.applyCall function values environment))
    (index : Nat) (node : AssemblyLisp.fetch st (.cell index)=some (function,arguments))
    (notQuote : function≠.atom 12) (notCond : function≠.atom 18)
    (fuel : Nat) (steps pending hits : I32) (s : StoreRecord) (m : Memory)
    (caller : Frame) (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (inputs : RawRecordEvaluationInputs env bounds st (first++second) (1+(firstCost+secondCost+gcCost)) ceiling
      before fuel steps pending hits s caller m w dynamic) :
    ∃ tau targetHeap actions s' m' w' pending' hits' dynamic',
      BrowserRun b actions
        ⟨s,caller,RepairedReader.evaluationCall 22 (.cell index) environment caller,w⟩
        ⟨s',caller,[const32 (runtimeWord (mapPtr tau originalRoot))],w'⟩ ∧
      RawRecordEvaluationState env bounds (AssemblyLisp.collect st2 targetHeap next) after
        (fuel-(1+(firstCost+secondCost+gcCost))) (steps+BitVec.ofNat 32 (1+(firstCost+secondCost+gcCost)))
        pending' hits' s' m' dynamic' ∧
      HeapPairing ⟨originalHeap,next⟩ ⟨targetHeap,next⟩ tau ∧ Encodable (mapPtr tau originalRoot) ∧
      next≤ceiling.heap ∧ after.finish≤ceiling.atoms ∧ lengthMem m≤lengthMem m' ∧
      EvaluationEffects w w' (first++second) ∧ ScanInput w' st2.world.keys := by
  let childCost:=firstCost+secondCost+gcCost
  let f:=evalCellFrame env.inst index environment
  let ready:=setLocalFrame f 2 (.int32 (copyIndex (runtimeWord (.cell index))))
  let d:=dynamicFieldsFrame env.inst (.cell index) environment function arguments
  let s1:=scanTickStore env.toScanRuntime s fuel steps
  let s2:=writeGlobal s1 11 {env.dynamicTemplate with val:=.int32 hits} (.int32 (hits+1))
  have positive : 0<fuel := by have enough:=inputs.enough; omega
  have tickState:=inputs.state.runtime.afterTick positive
  have native:=RepairedReader.read_native_tick_entry inputs.state.runtime.toReadRuntimeState positive caller inputs.instanceEq
    22 env.evalAddress [.i32,.i32] [.i32] [.int32 (runtimeWord (.cell index)),.int32 (runtimeWord environment)]
    (EvalBody.nilCheck 0++EvalBody.evalRest) env.evalBinding env.evalClosure rfl
  have entered : ReduceTrans (s,caller,RepairedReader.evaluationCall 22 (.cell index) environment caller)
      (s1,caller,[.local 1 f [.label 1 [] (toEList (EvalBody.nilCheck 0++EvalBody.evalRest))]]) := by
    simpa [RepairedReader.evaluationCall,s1,f,vToEList,nZeros,evalCellFrame,const32,Int.zero,bitzero] using native
  obtain ⟨_,entryRun,_⟩:=browser_run_of_reduceTrans entered b w
  have cell:=RepairedReader.eval_cell_after_tick env st (fuel-1) before.finish (steps+1) (BitVec.ofNat 32 st.cache.toNat)
    pending (BitVec.ofNat 32 bounds.scratch) hits s1 m index environment function arguments tickState inputs.state.memory node
  obtain ⟨_,cellRun,_⟩:=browser_run_of_reduceTrans cell b w
  have applicationPrefix:=RepairedReader.dynamic_application_call_prefix env st (fuel-1) before.finish (steps+1)
    (BitVec.ofNat 32 st.cache.toNat) pending (BitVec.ofNat 32 bounds.scratch) hits s1 m ready
    (.cell index) environment function arguments tickState inputs.state.memory
    (by simp [ready,f,setLocalFrame,evalCellFrame]) node notQuote notCond
  obtain ⟨_,applicationEntry,_⟩:=browser_run_of_reduceTrans applicationPrefix b w
  have childState : RawRecordEvaluationState env bounds st before (fuel-1) (steps+BitVec.ofNat 32 1)
      pending (hits+1) s2 m dynamic :=
    ⟨tickState.afterDynamic,inputs.state.memory,inputs.state.nameMemory,inputs.state.pages,inputs.state.records,inputs.state.fields⟩
  have childInputs:=inputs.afterSilent childState (EvaluationEffects.refl w)
    (used:=1) (childCost:=childCost) (by omega) (childCaller:=d) rfl
  obtain ⟨tau,targetHeap,_,sFinal,mFinal,wFinal,pendingFinal,hitsFinal,dynamicFinal,childRun,
      finalState,paired,resultEncoded,heapBound,atomBound,growth,effects,inputFinal⟩:=
    raw_evaluation_application_paired_collected env bounds b profile maximum address binding closure
      before middle after st st1 st2 function arguments environment values result originalResult originalRoot
      src originalHeap next sigma first second firstCost secondCost gcCost ceiling firstSource secondSource
      sourcePair cut resultEq gcSource order closed peak firstIH secondIH
      (fuel-1) (steps+BitVec.ofNat 32 1) pending (hits+1) s2 m d w dynamic childInputs
  have dynamicReturn:=browser_native_return b s2 sFinal ready d d w wFinal _ _ (runtimeWord (mapPtr tau originalRoot)) childRun
  have body:=browser_run_trans cellRun (browser_run_trans applicationEntry dynamicReturn)
  have returned:=browser_native_return b s1 sFinal caller f ready w wFinal _ _ (runtimeWord (mapPtr tau originalRoot)) body
  have fuelEq : fuel-1-childCost=fuel-(1+childCost) := by omega
  have stepsEq : steps+BitVec.ofNat 32 1+BitVec.ofNat 32 childCost=steps+BitVec.ofNat 32 (1+childCost) := by
    rw [BitVec.add_assoc,←BitVec.ofNat_add]
  change RawRecordEvaluationState env bounds (AssemblyLisp.collect st2 targetHeap next) after
    (fuel-1-childCost) (steps+BitVec.ofNat 32 1+BitVec.ofNat 32 childCost)
    pendingFinal hitsFinal sFinal mFinal dynamicFinal at finalState
  rw [fuelEq,stepsEq] at finalState
  exact ⟨tau,targetHeap,_,sFinal,mFinal,wFinal,pendingFinal,hitsFinal,dynamicFinal,browser_run_trans entryRun returned,
    finalState,paired,resultEncoded,heapBound,atomBound,growth,effects,inputFinal⟩

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.raw_state_heap_fresh
#print axioms SectorLisp.WasmBridge.RawGcBoundary.heap_pairing_source_fresh
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_collection_peak
#print axioms SectorLisp.WasmBridge.RawGcBoundary.raw_paired_collect_simulation

#print axioms SectorLisp.WasmBridge.RawGcBoundary.raw_evaluation_application_paired_collected

#print axioms SectorLisp.WasmBridge.RawGcBoundary.raw_evaluation_ordinary_paired_collected
