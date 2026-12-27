import SectorLispWasm.RepairedEvaluatorZeroAbort
import SectorLispWasm.RepairedPairedEvlis
import SectorLispWasm.RepairedPairedExactBase
import SectorLispWasm.RepairedPairedEvlisFailure

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm IrisWasm

/-- Evlis17 constructs a successful head from the SAME general paired child
contract, prepares the actual saved tail arguments, then derives its zero-fuel
tick failure from the returned raw store. All parent labels/locals and alloc12
remain suspended in the exact abort continuation. No future failed execution
is an input. Exact-cost inputs permit arbitrary remaining input; the successful head
contract still must be constructed for each branch. Precise READ remains open. -/
theorem paired_precise_evlis_head_zero_abort (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (abort : EvaluatorAbortRuntime env) (before after : SourceNames)
    (st out : AssemblyLisp.EvalState) (arguments expression savedTail environment head : Ptr)
    (events : List X86.BiosEvent) (headCost : Nat) (ceiling : EvaluationCeiling)
    (different : arguments≠.atom 0) (found : AssemblyLisp.fetch st arguments=some (expression,savedTail))
    (headIH : PairedPreciseEvaluationSimulation env bounds b st out before after head events headCost ceiling
      (fun sigma => RepairedReader.evaluationCall 22 (mapPtr sigma expression) (mapPtr sigma environment))) :
    ∀ (actual : AssemblyLisp.EvalState) (sigma : Nat → Nat) (fuel : Nat)
      (steps pending hits : I32) (s : StoreRecord) (m : Memory) (caller : Frame) (w : HostWorld)
      (dynamic : List (Nat × List X86.Byte)),
      PairedEvaluationState st actual sigma before →
      RawRecordExactEvaluationInputs env bounds actual events (1+headCost) ceiling before fuel steps pending hits s caller m w dynamic →
      fuel=1+headCost →
      PairedEvlisHeadAbortResult env bounds b st out sigma after arguments environment head events headCost ceiling steps s caller m w := by
  intro actual sigma fuel steps pending hits s m caller w dynamic paired inputs exhausted
  let s1:=scanTickStore env.toScanRuntime s fuel steps
  let f:=evlisSavedFrame env.inst (mapPtr sigma arguments) (mapPtr sigma environment)
    (mapPtr sigma expression) (mapPtr sigma savedTail)
  have positive : 0<fuel := by omega
  have tickState : RawRecordEvaluationState env bounds actual before (fuel-1) (steps+1) pending hits s1 m dynamic :=
    ⟨inputs.state.runtime.afterTick positive,inputs.state.memory,inputs.state.nameMemory,
      inputs.state.pages,inputs.state.records,inputs.state.fields⟩
  have headInputs:=inputs.afterSilent tickState (EvaluationEffects.hit w 6)
    (used:=1) (childCost:=headCost) (by omega) (childCaller:=f) rfl
  obtain ⟨actualHead,tau,pairedHead,savedHeadMap,headActions,sHead,mHead,wHead,
      headPending,headHits,headDynamic,headRun,headState,headHeap,headAtoms,headEncoded,
      headGrowth,headEffects,headInput⟩:=
    headIH actual sigma (fuel-1) (steps+1) pending hits s1 m f (hitWorld w 6) dynamic paired headInputs
  have fuelHead : fuel-1-headCost=0 := by omega
  have stepsHead : steps+1+BitVec.ofNat 32 headCost=steps+BitVec.ofNat 32 (1+headCost) := by
    rw [BitVec.add_assoc,show (1:I32)=BitVec.ofNat 32 1 from rfl,←BitVec.ofNat_add]
  rw [fuelHead,stepsHead] at headState
  let f4:=setLocalFrame f 4 (.int32 (runtimeWord (mapPtr tau head)))
  let rest:=toEList (evlisAfterHead.drop 4)
  have code : evlisAfterHead=evlisAfterHead.take 4++evlisAfterHead.drop 4 := rfl
  have prepared:=evlis_saved_tail_arguments sHead env.inst (mapPtr sigma arguments) (mapPtr sigma environment)
    (mapPtr sigma expression) (mapPtr sigma savedTail) (mapPtr tau head)
  have preparedRest : ReduceTrans (sHead,f,[const32 (runtimeWord (mapPtr tau head))]++toEList evlisAfterHead)
      (sHead,f4,[const32 (runtimeWord (mapPtr sigma savedTail)),const32 (runtimeWord (mapPtr sigma environment)),
        .basic (.call 17)]++rest) := by
    rw [code]
    simpa only [ReduceTrans,ReduceTuple,toEList,List.map_append,List.append_assoc,f,f4,rest] using
      reduceTrans_append prepared rest
  obtain ⟨prepareActions,prepareRun,_⟩:=browser_run_of_reduceTrans preparedRest b wHead
  have headThrough:=browser_run_trans (browser_run_append headRun (toEList evlisAfterHead)) prepareRun
  have tailAbort:=headState.runtime.evlis_zero_abort abort f4
    (by simp only [f4,f,setLocalFrame,evlisSavedFrame])
    (runtimeWord (mapPtr sigma savedTail)) (runtimeWord (mapPtr sigma environment))
  obtain ⟨abortCode,hole,abortCore,abortPending⟩:=(tailAbort.append rest).native caller 1
  obtain ⟨abortActions,abortRun,_⟩:=browser_run_of_reduceTrans abortCore b wHead
  have actualFound:=paired_original_fetch paired.heap paired.included paired.atoms inputs.state found
  have actualDifferent : mapPtr sigma arguments≠.atom 0 := by
    cases arguments with
    | atom symbol => simpa only [mapPtr,Ptr.atom.injEq] using different
    | cell address => intro impossible;cases impossible
  obtain ⟨entryActions,entry⟩:=RepairedReader.evlis_head_call_prefix env actual fuel before.finish steps
    (BitVec.ofNat 32 actual.cache.toNat) pending (BitVec.ofNat 32 bounds.scratch) hits s m caller b w
    (mapPtr sigma arguments) (mapPtr sigma environment) (mapPtr sigma expression) (mapPtr sigma savedTail)
    inputs.state.runtime inputs.state.memory positive inputs.instanceEq actualDifferent actualFound
  have wrapped:=browser_run_native (browser_run_label headThrough 1 []) caller 1
  have complete:=browser_run_trans entry (browser_run_trans wrapped abortRun)
  have effects : EvaluationEffects w wHead events := by
    simpa only [List.nil_append] using (EvaluationEffects.hit w 6).trans headEffects
  refine ⟨actualHead,tau,entryActions++(headActions++prepareActions++abortActions),sHead,mHead,wHead,headPending,headHits,headDynamic,abortCode,hole,
    pairedHead,savedHeadMap,headState,headHeap,headAtoms,headEncoded,headGrowth,effects,?_,?_,abortPending,?_⟩
  · rw [pairedHead.world];exact headInput
  · exact complete
  · intro later final run
    exact browser_abort_terminal b sHead caller wHead abortCode 1 0 hole abortPending run

/-- A genuine original NIL head needs no child IH or future target run.
Its full Eval22 return precedes the actual tail17 abort at parent fuel2.
The remaining input queue is arbitrary and is preserved. -/
theorem paired_precise_evlis_nil_head_zero_abort (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (abort : EvaluatorAbortRuntime env) (names : SourceNames) (st : AssemblyLisp.EvalState)
    (arguments savedTail environment : Ptr) (ceiling : EvaluationCeiling)
    (different : arguments≠.atom 0) (found : AssemblyLisp.fetch st arguments=some (.atom 0,savedTail)) :
    ∀ (actual : AssemblyLisp.EvalState) (sigma : Nat → Nat) (steps pending hits : I32)
      (s : StoreRecord) (m : Memory) (caller : Frame) (w : HostWorld) (dynamic : List (Nat × List X86.Byte)),
      PairedEvaluationState st actual sigma names →
      RawRecordExactEvaluationInputs env bounds actual [] 2 ceiling names 2 steps pending hits s caller m w dynamic →
      PairedEvlisHeadAbortResult env bounds b st st sigma names arguments environment (.atom 0) [] 1 ceiling steps s caller m w := by
  intro actual sigma steps pending hits s m caller w dynamic paired inputs
  exact paired_precise_evlis_head_zero_abort env bounds b abort names names st st arguments (.atom 0) savedTail environment
    (.atom 0) [] 1 ceiling different found (paired_precise_eval_nil env bounds b names st environment ceiling)
    actual sigma 2 steps pending hits s m caller w dynamic paired inputs rfl

/-- A genuine original QUOTE head likewise constructs the full prefix without
any child IH. Its selected original value may be cell-valued; the parent
fails before tail dispatch or allocation and retains the returned heap/map. -/
theorem paired_precise_evlis_quote_head_zero_abort (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (abort : EvaluatorAbortRuntime env) (names : SourceNames) (effects : AssemblyLisp.PrimitiveEffects)
    (st : AssemblyLisp.EvalState) (arguments savedTail environment quoted value rest : Ptr) (address : Nat)
    (ceiling : EvaluationCeiling) (different : arguments≠.atom 0)
    (found : AssemblyLisp.fetch st arguments=some (.cell address,savedTail))
    (quote : AssemblyLisp.fetch st (.cell address)=some (.atom 12,quoted))
    (valueFound : AssemblyLisp.fetch st quoted=some (value,rest)) :
    ∀ (actual : AssemblyLisp.EvalState) (sigma : Nat → Nat) (steps pending hits : I32)
      (s : StoreRecord) (m : Memory) (caller : Frame) (w : HostWorld) (dynamic : List (Nat × List X86.Byte)),
      PairedEvaluationState st actual sigma names →
      RawRecordExactEvaluationInputs env bounds actual [] 2 ceiling names 2 steps pending hits s caller m w dynamic →
      PairedEvlisHeadAbortResult env bounds b st st sigma names arguments environment value [] 1 ceiling steps s caller m w := by
  intro actual sigma steps pending hits s m caller w dynamic paired inputs
  exact paired_precise_evlis_head_zero_abort env bounds b abort names names st st arguments (.cell address) savedTail environment
    value [] 1 ceiling different found (paired_precise_eval_quote env bounds b names effects st address environment quoted value rest
      ceiling quote valueFound) actual sigma 2 steps pending hits s m caller w dynamic paired inputs rfl

/-- Finite original symbol lookup constructs every head call without a child IH,
then the parent tail aborts at exact fuel2+lookupCost. Remaining input, the
returned symbol value, heap/map and earlier host observations are retained. -/
theorem paired_precise_evlis_symbol_head_zero_abort (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (abort : EvaluatorAbortRuntime env) (names : SourceNames) (st : AssemblyLisp.EvalState)
    (arguments savedTail environment result : Ptr) (symbol lookupCost : Nat) (ceiling : EvaluationCeiling)
    (different : arguments≠.atom 0) (found : AssemblyLisp.fetch st arguments=some (.atom symbol,savedTail))
    (nonzero : symbol≠0) (lookup : AssocCost st.data.heap (.atom symbol) environment result lookupCost)
    (encoded : Encodable (.atom symbol)) :
    ∀ (actual : AssemblyLisp.EvalState) (sigma : Nat → Nat) (steps pending hits : I32)
      (s : StoreRecord) (m : Memory) (caller : Frame) (w : HostWorld) (dynamic : List (Nat × List X86.Byte)),
      PairedEvaluationState st actual sigma names →
      RawRecordExactEvaluationInputs env bounds actual [] (1+(1+lookupCost)) ceiling names (1+(1+lookupCost))
        steps pending hits s caller m w dynamic →
      PairedEvlisHeadAbortResult env bounds b st st sigma names arguments environment result [] (1+lookupCost) ceiling steps s caller m w := by
  intro actual sigma steps pending hits s m caller w dynamic paired inputs
  exact paired_precise_evlis_head_zero_abort env bounds b abort names names st st arguments (.atom symbol) savedTail environment
    result [] (1+lookupCost) ceiling different found
    (paired_precise_eval_symbol env bounds b names st symbol environment result lookupCost ceiling nonzero lookup encoded)
    actual sigma (1+(1+lookupCost)) steps pending hits s m caller w dynamic paired inputs rfl

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evlis_head_zero_abort
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evlis_nil_head_zero_abort
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evlis_quote_head_zero_abort
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evlis_symbol_head_zero_abort
