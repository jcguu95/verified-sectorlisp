import SectorLispWasm.RepairedPairedPreciseApplication
import SectorLispWasm.RepairedCollectorZeroAbort
import SectorLispWasm.RepairedPairedPreciseFrozenRead
import SectorLispWasm.RepairedPairedExactBase

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm IrisWasm

/-- Actual native17 Evlis NIL uses exactly one tick with arbitrary remaining input.
No child IH, extra input-fuel reserve or future machine run is required. -/
theorem paired_precise_evlis_nil (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (names : SourceNames) (st : AssemblyLisp.EvalState) (environment : Ptr) (ceiling : EvaluationCeiling) :
    PairedPreciseEvaluationSimulation env bounds b st st names names (.atom 0) [] 1 ceiling
      (fun sigma => RepairedReader.evaluationCall 17 (.atom 0) (mapPtr sigma environment)) := by
  intro actual sigma fuel steps pending hits s m caller w dynamic paired inputs
  obtain ⟨actions,run,state,effects⟩:=raw_nil_correct env bounds actual names fuel steps pending hits s m caller b w dynamic
    (mapPtr sigma environment) inputs.state (by have enough:=inputs.enough;omega) inputs.instanceEq
    17 env.evlisAddress [.i32,.i32,.i32,.i32] 5 EvalBody.evlisRest env.evlisBinding env.evlisClosure
  exact PairedEvaluationResult.same_map paired
    ⟨actions,_,m,hitWorld w 5,pending,hits,dynamic,run,state,inputs.heapBound,inputs.atomBound,
      by change 0<32768;decide,Nat.le_refl _,effects,effects.remainingInput inputs.input (by simp)⟩

/-- A real application20 prefix returns its Evlis and Apply children before
collect16 saves the frontier and copy15 reaches abort4. Full source/actual heaps,
names, maps, raw globals and ordered earlier I/O survive in the actual suspended
collector continuation; there is no synthetic return or resumed collection. -/
def PairedApplicationCollectorAbortResult (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (source out : AssemblyLisp.EvalState) (sigma : Nat → Nat) (after : SourceNames)
    (function arguments environment result : Ptr) (events : List X86.BiosEvent) (cost : Nat) (ceiling : EvaluationCeiling)
    (steps : I32) (s : StoreRecord) (caller : Frame) (m : Memory) (w : HostWorld) : Prop :=
  ∃ actual tau actions s' m' w' pending' hits' dynamic' code hole,
    PairedEvaluationState out actual tau after ∧ SavedPairMap source.data.next sigma tau ∧
    RawRecordEvaluationState env bounds actual after 0 (steps+BitVec.ofNat 32 cost)
      pending' hits' s' m' dynamic' ∧ actual.data.next≤ceiling.heap ∧ after.finish≤ceiling.atoms ∧
    Encodable (mapPtr tau result) ∧ lengthMem m≤lengthMem m' ∧ EvaluationEffects w w' events ∧
    ScanInput w' out.world.keys ∧
    BrowserRun b actions ⟨s,caller,RepairedReader.applicationCall (mapPtr sigma function)
      (mapPtr sigma arguments) (mapPtr sigma environment) caller,w⟩ ⟨s',caller,code,w'⟩ ∧
    toVal code=some (.callHostV (.tf [.i32,.i32] []) (.hostfuncidx 4) [.int32 1,.int32 0] hole) ∧
    ∀ later final, BrowserRun b later ⟨s',caller,code,w'⟩ final → later=[] ∧ final=⟨s',caller,code,w'⟩

/-- SAME precise successful children construct the actual application prefix;
its returned zero-fuel state constructs the next actual collector/copy abort.
No successful source collection, future failed run or empty input is assumed. -/
theorem paired_precise_application_collector_zero_abort (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (abort : EvaluatorAbortRuntime env) (profile : RepairedReader.EvaluatorCopyProfile env)
    (address : Nat) (binding : env.inst.funcs[16]?=some address)
    (closure : env.funcs[address]?=some (.funcNative env.inst (.tf [.i32,.i32] [.i32])
      [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body))
    (before middle after : SourceNames) (st st1 st2 : AssemblyLisp.EvalState)
    (function arguments environment values result : Ptr) (first second : List X86.BiosEvent)
    (firstCost secondCost : Nat) (ceiling : EvaluationCeiling)
    (oldFunction : OldPtr st.data.next function) (oldEnvironment : OldPtr st.data.next environment)
    (frontier1 : st.data.next≤st1.data.next) (firstSource : SourceTraceEffects st st1 first)
    (firstIH : PairedPreciseEvaluationSimulation env bounds b st st1 before middle values first firstCost ceiling
      (fun sigma => RepairedReader.evaluationCall 17 (mapPtr sigma arguments) (mapPtr sigma environment)))
    (secondIH : PairedPreciseEvaluationSimulation env bounds b st1 st2 middle after result second secondCost ceiling
      (fun sigma => RepairedReader.applyCall (mapPtr sigma function) (mapPtr sigma values) (mapPtr sigma environment))) :
    ∀ (actual : AssemblyLisp.EvalState) (sigma : Nat → Nat) (fuel : Nat) (steps pending hits : I32)
      (s : StoreRecord) (m : Memory) (caller : Frame) (w : HostWorld) (dynamic : List (Nat × List X86.Byte)),
      PairedEvaluationState st actual sigma before →
      RawRecordExactEvaluationInputs env bounds actual (first++second) (firstCost+secondCost) ceiling before
        fuel steps pending hits s caller m w dynamic → fuel=firstCost+secondCost →
      PairedApplicationCollectorAbortResult env bounds b st st2 sigma after function arguments environment result
        (first++second) (firstCost+secondCost) ceiling steps s caller m w := by
  intro actual sigma fuel steps pending hits s m caller w dynamic paired inputs exhausted
  let f:=RepairedReader.applicationSavedFrame env.inst (mapPtr sigma function) (mapPtr sigma arguments)
    (mapPtr sigma environment) st.data.next
  let rest:=toEList ([.setLocal 5]++RepairedReader.applicationCollectCall)
  obtain ⟨entryActions,entryRun⟩:=RepairedReader.application_evlis_prefix env actual fuel before.finish steps
    (BitVec.ofNat 32 actual.cache.toNat) pending (BitVec.ofNat 32 bounds.scratch) hits s m caller b w
    (mapPtr sigma function) (mapPtr sigma arguments) (mapPtr sigma environment) inputs.state.runtime inputs.instanceEq
  rw [←paired.heap.nextEq] at entryRun
  have firstState : RawRecordEvaluationState env bounds actual before (fuel-0) (steps+BitVec.ofNat 32 0)
      pending hits s m dynamic := by simpa using inputs.state
  have firstInputs:=((inputs.tracePrefix (ceilingCost:=firstCost) (by omega)).afterSilent firstState
    (EvaluationEffects.hit w 4) (used:=0) (childCost:=firstCost) (by omega) (childCaller:=f) rfl)
  simp only [Nat.sub_zero,BitVec.add_zero] at firstInputs
  obtain ⟨actual1,sigma1,paired1,saved1,firstActions,s1,m1,w1,pending1,hits1,dynamic1,firstRun,state1,heap1,atoms1,
      encoded1,growth1,effects1,input1⟩:=
    firstIH actual sigma fuel steps pending hits s m f (hitWorld w 4) dynamic paired firstInputs
  let f4:=RepairedReader.applicationValuesFrame env.inst (mapPtr sigma function) (mapPtr sigma arguments)
    (mapPtr sigma environment) st.data.next (mapPtr sigma1 values)
  have actualFirst : EvaluationEffects w w1 first := by
    simpa only [List.nil_append] using (EvaluationEffects.hit w 4).trans effects1
  have secondParent:=inputs.afterPrefix (paired.trace paired1 firstSource)
    actualFirst state1 heap1 atoms1 growth1 (used:=firstCost) (childCost:=secondCost)
    (by omega) (childCaller:=f4) rfl
  have secondState : RawRecordEvaluationState env bounds actual1 middle ((fuel-firstCost)-0)
      ((steps+BitVec.ofNat 32 firstCost)+BitVec.ofNat 32 0) pending1 hits1 s1 m1 dynamic1 := by
    simpa using state1
  have secondInputs:=secondParent.afterSilent secondState (EvaluationEffects.refl w1)
    (used:=0) (childCost:=secondCost) (by omega) (childCaller:=f4) rfl
  simp only [Nat.sub_zero,BitVec.add_zero] at secondInputs
  obtain ⟨actual2,sigma2,paired2,saved2,secondActions,s2,m2,w2,pending2,hits2,dynamic2,secondRun,state2,heap2,atoms2,
      encoded2,growth2,effects2,input2⟩:=
    secondIH actual1 sigma1 (fuel-firstCost) (steps+BitVec.ofNat 32 firstCost)
      pending1 hits1 s1 m1 f4 w1 dynamic1 paired1 secondInputs
  have functionSaved:=saved_pair_pointer saved1 oldFunction
  have environmentSaved:=saved_pair_pointer saved1 oldEnvironment
  simp only [functionSaved,environmentSaved] at secondRun
  let f5:=setLocalFrame f4 5 (.int32 (runtimeWord (mapPtr sigma2 result)))
  obtain ⟨saveValuesActions,saveValues,_⟩:=browser_run_of_reduceTrans
    (RepairedReader.application_apply_arguments env s1 (mapPtr sigma function) (mapPtr sigma arguments)
      (mapPtr sigma environment) (mapPtr sigma1 values) st.data.next) b w1
  obtain ⟨saveResultActions,saveResult,_⟩:=browser_run_of_reduceTrans
    (RepairedReader.application_collect_arguments env s2 (mapPtr sigma function) (mapPtr sigma arguments)
      (mapPtr sigma environment) (mapPtr sigma1 values) (mapPtr sigma2 result) st.data.next) b w2
  have firstBody:=browser_run_trans (browser_run_append firstRun (toEList RepairedReader.applicationAfterEvlis)) saveValues
  have secondBody:=browser_run_trans (browser_run_append secondRun rest) saveResult
  have body:=browser_run_trans firstBody secondBody
  have prefixRun:=browser_run_trans entryRun (browser_run_native (browser_run_label body 1 []) caller 1)
  have saved:=saved_pair_map_trans saved1 (saved_pair_map_mono frontier1 saved2)
  have fuelEq : fuel-firstCost-secondCost=0 := by omega
  have stepsEq : steps+BitVec.ofNat 32 firstCost+BitVec.ofNat 32 secondCost=
      steps+BitVec.ofNat 32 (firstCost+secondCost) := by
    rw [BitVec.add_assoc,←BitVec.ofNat_add]
  rw [fuelEq,stepsEq] at state2
  have collectorAbort:=state2.runtime.collect_zero_abort abort profile f5
    (by rfl) address st.data.next (mapPtr sigma2 result)
    binding closure
  obtain ⟨abortCode,hole,abortCore,abortPending⟩:=collectorAbort.native caller 1
  obtain ⟨abortActions,abortRun,_⟩:=browser_run_of_reduceTrans abortCore b w2
  have complete:=browser_run_trans prefixRun abortRun
  refine ⟨actual2,sigma2,entryActions++((firstActions++saveValuesActions)++(secondActions++saveResultActions))++abortActions,
    s2,m2,w2,pending2,hits2,dynamic2,abortCode,hole,paired2,saved,state2,heap2,atoms2,encoded2,
    Nat.le_trans growth1 growth2,actualFirst.trans effects2,?_,complete,abortPending,?_⟩
  · rw [paired2.world];exact input2
  · intro later final run
    exact browser_abort_terminal b s2 caller w2 abortCode 1 0 hole abortPending run

/-- The ORIGINAL frozen named READ derives every actual Apply19/native31 child
without a READ IH or target parser/run oracle. The resulting READ heap/names and
input/output survive the real application20/collect16/copy15 zero-fuel abort.
The first Evlis child and original initial representation/protected domain duties
remain explicit; no initialized whole-program reachability is asserted. -/
theorem paired_precise_original_read_collector_zero_abort (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (abort : EvaluatorAbortRuntime env) (profile : RepairedReader.EvaluatorCopyProfile env)
    (address : Nat) (binding : env.inst.funcs[16]?=some address)
    (closure : env.funcs[address]?=some (.funcNative env.inst (.tf [.i32,.i32] [.i32])
      [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body))
    (metadata : PrimitiveSourceMetadata) (before middle after : SourceNames) (st st1 st2 : AssemblyLisp.EvalState)
    (arguments environment values result firstValue tail : Ptr) (first second : List X86.BiosEvent)
    (firstCost readCost : Nat) (ceiling : EvaluationCeiling)
    (oldEnvironment : OldPtr st.data.next environment) (frontier1 : st.data.next≤st1.data.next)
    (firstSource : SourceTraceEffects st st1 first)
    (firstIH : PairedPreciseEvaluationSimulation env bounds b st st1 before middle values first firstCost ceiling
      (fun sigma => RepairedReader.evaluationCall 17 (mapPtr sigma arguments) (mapPtr sigma environment)))
    (read : NamedReadCost metadata st1 values firstValue environment st2 result second readCost middle after)
    (found : AssemblyLisp.fetch st1 values=some (firstValue,tail))
    (heapBound : st2.data.next≤ceiling.heap) (atomBound : after.finish≤ceiling.atoms)
    (below : ∀ symbol p q,st1.atomicFields symbol=some (p,q) → symbol+3<middle.finish) :
    ∀ (actual : AssemblyLisp.EvalState) (sigma : Nat → Nat) (fuel : Nat) (steps pending hits : I32)
      (s : StoreRecord) (m : Memory) (caller : Frame) (w : HostWorld) (dynamic : List (Nat × List X86.Byte)),
      PairedEvaluationState st actual sigma before →
      RawRecordExactEvaluationInputs env bounds actual (first++second) (firstCost+(readCost+1)) ceiling before
        fuel steps pending hits s caller m w dynamic → fuel=firstCost+(readCost+1) →
      PairedApplicationCollectorAbortResult env bounds b st st2 sigma after (.atom 23) arguments environment result
        (first++second) (firstCost+(readCost+1)) ceiling steps s caller m w := by
  have readIH:=paired_precise_evaluation_frozen_read env bounds b read
    (symbol:=23) (by rfl) found ceiling heapBound atomBound below
  exact paired_precise_application_collector_zero_abort env bounds b abort profile address binding closure before middle after
    st st1 st2 (.atom 23) arguments environment values result first second firstCost (readCost+1) ceiling
    (by trivial) oldEnvironment frontier1 firstSource firstIH readIH

/-- Genuine original READ after the actual NIL Evlis17 return needs no child
IH. Every original finite parser branch is constructed by the READ theorem;
its returned heap/names/I/O and remaining input survive actual collector abort.
The original NIL argument fetch and initial protected field domain are explicit,
so this is not an initialized reachability claim. -/
theorem paired_precise_original_read_nil_collector_zero_abort (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (abort : EvaluatorAbortRuntime env) (profile : RepairedReader.EvaluatorCopyProfile env)
    (address : Nat) (binding : env.inst.funcs[16]?=some address)
    (closure : env.funcs[address]?=some (.funcNative env.inst (.tf [.i32,.i32] [.i32])
      [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body))
    (metadata : PrimitiveSourceMetadata) (before after : SourceNames) (st out : AssemblyLisp.EvalState)
    (environment result firstValue tail : Ptr) (events : List X86.BiosEvent) (readCost : Nat) (ceiling : EvaluationCeiling)
    (oldEnvironment : OldPtr st.data.next environment)
    (read : NamedReadCost metadata st (.atom 0) firstValue environment out result events readCost before after)
    (found : AssemblyLisp.fetch st (.atom 0)=some (firstValue,tail))
    (heapBound : out.data.next≤ceiling.heap) (atomBound : after.finish≤ceiling.atoms)
    (below : ∀ symbol p q,st.atomicFields symbol=some (p,q) → symbol+3<before.finish) :
    ∀ (actual : AssemblyLisp.EvalState) (sigma : Nat → Nat) (fuel : Nat) (steps pending hits : I32)
      (s : StoreRecord) (m : Memory) (caller : Frame) (w : HostWorld) (dynamic : List (Nat × List X86.Byte)),
      PairedEvaluationState st actual sigma before →
      RawRecordExactEvaluationInputs env bounds actual events (1+(readCost+1)) ceiling before
        fuel steps pending hits s caller m w dynamic → fuel=1+(readCost+1) →
      PairedApplicationCollectorAbortResult env bounds b st out sigma after (.atom 23) (.atom 0) environment result
        events (1+(readCost+1)) ceiling steps s caller m w := by
  simpa only [List.nil_append,mapPtr] using
    paired_precise_original_read_collector_zero_abort env bounds b abort profile address binding closure metadata before before after
      st st out (.atom 0) environment (.atom 0) result firstValue tail [] events 1 readCost ceiling oldEnvironment
      (Nat.le_refl _) (SourceWorldEffects.refl st.world) (paired_precise_evlis_nil env bounds b before st environment ceiling)
      read found heapBound atomBound below

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_application_collector_zero_abort
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_original_read_collector_zero_abort

#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evlis_nil
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_original_read_nil_collector_zero_abort
