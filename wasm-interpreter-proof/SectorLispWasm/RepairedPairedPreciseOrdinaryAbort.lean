import SectorLispWasm.RepairedPairedPreciseQuotedReadAbort
import SectorLispWasm.RepairedPairedPreciseOrdinary

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm IrisWasm

private theorem abort_mapped_not_atom (sigma : Nat → Nat) {pointer : Ptr} {symbol : Nat}
    (different : pointer≠.atom symbol) : mapPtr sigma pointer≠.atom symbol := by
  cases pointer with
  | atom value => simpa only [mapPtr,Ptr.atom.injEq] using different
  | cell address => intro impossible;cases impossible

private theorem abort_pending_native (code : List AdministrativeInstruction) (hole : Llholed) (frame : Frame)
    (pending : toVal code=some (.callHostV (.tf [.i32,.i32] []) (.hostfuncidx 4) [.int32 1,.int32 0] hole)) :
    toVal [.local 1 frame [.label 1 [] code]]=some (.callHostV (.tf [.i32,.i32] []) (.hostfuncidx 4)
      [.int32 1,.int32 0] (.local [] 1 frame (.label [] 1 [] hole []) [])) := by
  have source : code=llfill hole [.callHost (.tf [.i32,.i32] []) (.hostfuncidx 4) [.int32 1,.int32 0]] :=
    (of_to_val _ _ pending).symm
  rw [source]
  exact to_of_val (.callHostV (.tf [.i32,.i32] []) (.hostfuncidx 4) [.int32 1,.int32 0]
    (.local [] 1 frame (.label [] 1 [] hole []) []))

/-- A real ordinary Eval22/native21 prefix reaches application20 before
collect16 saves the frontier and copy15 reaches abort4. Full source/actual heaps,
names, maps, raw globals and ordered earlier I/O survive in the actual suspended
collector continuation; there is no synthetic return or resumed collection. -/
def PairedOrdinaryCollectorAbortResult (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (source out : AssemblyLisp.EvalState) (sigma : Nat → Nat) (after : SourceNames)
    (index : Nat) (environment result : Ptr) (events : List X86.BiosEvent) (cost : Nat) (ceiling : EvaluationCeiling)
    (steps : I32) (s : StoreRecord) (caller : Frame) (m : Memory) (w : HostWorld) : Prop :=
  ∃ actual tau actions s' m' w' pending' hits' dynamic' code hole,
    PairedEvaluationState out actual tau after ∧ SavedPairMap source.data.next sigma tau ∧
    RawRecordEvaluationState env bounds actual after 0 (steps+BitVec.ofNat 32 cost)
      pending' hits' s' m' dynamic' ∧ actual.data.next≤ceiling.heap ∧ after.finish≤ceiling.atoms ∧
    Encodable (mapPtr tau result) ∧ lengthMem m≤lengthMem m' ∧ EvaluationEffects w w' events ∧
    ScanInput w' out.world.keys ∧
    BrowserRun b actions ⟨s,caller,RepairedReader.evaluationCall 22 (mapPtr sigma (.cell index)) (mapPtr sigma environment) caller,w⟩ ⟨s',caller,code,w'⟩ ∧
    toVal code=some (.callHostV (.tf [.i32,.i32] []) (.hostfuncidx 4) [.int32 1,.int32 0] hole) ∧
    ∀ later final, BrowserRun b later ⟨s',caller,code,w'⟩ final → later=[] ∧ final=⟨s',caller,code,w'⟩

/-- Actual Eval22 tick/current fetch/native21 dynamic11 update wraps SAME
precise successful children and their constructed collector/copy abort.
All outer local/label frames remain suspended; no return is synthesized.
No successful source collection, future failed run or empty input is assumed. -/
theorem paired_precise_ordinary_collector_zero_abort (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (abort : EvaluatorAbortRuntime env) (profile : RepairedReader.EvaluatorCopyProfile env)
    (address : Nat) (binding : env.inst.funcs[16]?=some address)
    (closure : env.funcs[address]?=some (.funcNative env.inst (.tf [.i32,.i32] [.i32])
      [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body))
    (before middle after : SourceNames) (st st1 st2 : AssemblyLisp.EvalState)
    (function arguments environment values result : Ptr) (first second : List X86.BiosEvent)
    (index : Nat)
    (node : AssemblyLisp.fetch st (.cell index)=some (function,arguments))
    (notQuote : function≠.atom 12) (notCond : function≠.atom 18)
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
      RawRecordExactEvaluationInputs env bounds actual (first++second) (1+(firstCost+secondCost)) ceiling before
        fuel steps pending hits s caller m w dynamic → fuel=1+(firstCost+secondCost) →
      PairedOrdinaryCollectorAbortResult env bounds b st st2 sigma after index environment result
        (first++second) (1+(firstCost+secondCost)) ceiling steps s caller m w := by
  intro actual sigma fuel steps pending hits s m caller w dynamic paired inputs exhausted
  let f:=RepairedReader.evalCellFrame env.inst (sigma index) (mapPtr sigma environment)
  let ready:=setLocalFrame f 2 (.int32 (copyIndex (runtimeWord (.cell (sigma index)))))
  let d:=RepairedReader.dynamicFieldsFrame env.inst (.cell (sigma index)) (mapPtr sigma environment)
    (mapPtr sigma function) (mapPtr sigma arguments)
  let s1:=scanTickStore env.toScanRuntime s fuel steps
  let s2:=writeGlobal s1 11 {env.dynamicTemplate with val:=.int32 hits} (.int32 (hits+1))
  have positive : 0<fuel := by have enough:=inputs.enough; omega
  have tickState:=inputs.state.runtime.afterTick positive
  have actualNode : AssemblyLisp.fetch actual (.cell (sigma index))=some (mapPtr sigma function,mapPtr sigma arguments) :=
    paired_original_fetch paired.heap paired.included paired.atoms inputs.state node
  have native:=RepairedReader.read_native_tick_entry inputs.state.runtime.toReadRuntimeState positive caller inputs.instanceEq
    22 env.evalAddress [.i32,.i32] [.i32]
    [.int32 (runtimeWord (.cell (sigma index))),.int32 (runtimeWord (mapPtr sigma environment))]
    (EvalBody.nilCheck 0++EvalBody.evalRest) env.evalBinding env.evalClosure rfl
  have entered : ReduceTrans (s,caller,RepairedReader.evaluationCall 22 (.cell (sigma index)) (mapPtr sigma environment) caller)
      (s1,caller,[.local 1 f [.label 1 [] (toEList (EvalBody.nilCheck 0++EvalBody.evalRest))]]) := by
    simpa [RepairedReader.evaluationCall,s1,f,vToEList,nZeros,RepairedReader.evalCellFrame,const32,Int.zero,bitzero] using native
  obtain ⟨entryActions,entryRun,_⟩:=browser_run_of_reduceTrans entered b w
  have cell:=RepairedReader.eval_cell_after_tick env actual (fuel-1) before.finish (steps+1)
    (BitVec.ofNat 32 actual.cache.toNat) pending (BitVec.ofNat 32 bounds.scratch) hits s1 m (sigma index)
    (mapPtr sigma environment) (mapPtr sigma function) (mapPtr sigma arguments) tickState inputs.state.memory actualNode
  obtain ⟨cellActions,cellRun,_⟩:=browser_run_of_reduceTrans cell b w
  have applicationPrefix:=RepairedReader.dynamic_application_call_prefix env actual (fuel-1) before.finish (steps+1)
    (BitVec.ofNat 32 actual.cache.toNat) pending (BitVec.ofNat 32 bounds.scratch) hits s1 m ready
    (.cell (sigma index)) (mapPtr sigma environment) (mapPtr sigma function) (mapPtr sigma arguments)
    tickState inputs.state.memory (by simp [ready,f,setLocalFrame,RepairedReader.evalCellFrame])
    actualNode (abort_mapped_not_atom sigma notQuote) (abort_mapped_not_atom sigma notCond)
  obtain ⟨applicationActions,applicationEntry,_⟩:=browser_run_of_reduceTrans applicationPrefix b w
  have childState : RawRecordEvaluationState env bounds actual before (fuel-1) (steps+BitVec.ofNat 32 1)
      pending (hits+1) s2 m dynamic :=
    ⟨tickState.afterDynamic,inputs.state.memory,inputs.state.nameMemory,inputs.state.pages,inputs.state.records,inputs.state.fields⟩
  have childInputs:=inputs.afterSilent childState (EvaluationEffects.refl w)
    (used:=1) (childCost:=firstCost+secondCost) (by omega) (childCaller:=d) rfl
  obtain ⟨actualFinal,tau,childActions,sFinal,mFinal,wFinal,pendingFinal,hitsFinal,dynamicFinal,abortCode,hole,
      pairedFinal,saved,finalState,heapBound,atomBound,resultEncoded,growth,effects,inputFinal,childRun,abortPending,_⟩:=
    paired_precise_application_collector_zero_abort env bounds b abort profile address binding closure before middle after
      st st1 st2 function arguments environment values result first second firstCost secondCost ceiling
      oldFunction oldEnvironment frontier1 firstSource firstIH secondIH
      actual sigma (fuel-1) (steps+BitVec.ofNat 32 1) pending (hits+1) s2 m d w dynamic paired childInputs (by omega)
  have wrapped:=browser_run_native (browser_run_label childRun 1 []) ready 1
  have body:=browser_run_trans cellRun (browser_run_trans applicationEntry wrapped)
  have complete:=browser_run_trans entryRun (browser_run_native (browser_run_label body 1 []) caller 1)
  have stepsEq : steps+BitVec.ofNat 32 1+BitVec.ofNat 32 (firstCost+secondCost)=
      steps+BitVec.ofNat 32 (1+(firstCost+secondCost)) := by
    rw [BitVec.add_assoc,←BitVec.ofNat_add]
  rw [stepsEq] at finalState
  have innerPending:=abort_pending_native abortCode hole d abortPending
  have finalPending:=abort_pending_native [.local 1 d [.label 1 [] abortCode]]
    (.local [] 1 d (.label [] 1 [] hole []) []) ready innerPending
  refine ⟨actualFinal,tau,entryActions++(cellActions++(applicationActions++childActions)),sFinal,mFinal,wFinal,
    pendingFinal,hitsFinal,dynamicFinal,[.local 1 ready [.label 1 [] [.local 1 d [.label 1 [] abortCode]]]],
    .local [] 1 ready (.label [] 1 [] (.local [] 1 d (.label [] 1 [] hole []) []) []) [],pairedFinal,saved,
    finalState,heapBound,atomBound,resultEncoded,growth,effects,inputFinal,complete,finalPending,?_⟩
  intro later final run
  exact browser_abort_terminal b sFinal caller wFinal _ 1 0 _ finalPending run

/-- A genuine original READ with a nonempty quoted argument is executed inside
actual ordinary Eval22/native21. Every successful child and original finite READ
parser branch is derived, then the real collector abort propagates through all
outer frames with the returned heap/names/map/counters and earlier I/O/input.
No child IH, future failed execution or initialized reachability is assumed;
initial representation/source liveness/capacity/protected-domain duties remain. -/
theorem paired_precise_eval_original_read_quote_collector_zero_abort (env : RepairedReader.EvaluatorRuntime)
    (bounds : ScanBounds) (b : HostBindings) (abort : EvaluatorAbortRuntime env)
    (profile : RepairedReader.EvaluatorCopyProfile env) (address : Nat)
    (binding : env.inst.funcs[16]?=some address)
    (closure : env.funcs[address]?=some (.funcNative env.inst (.tf [.i32,.i32] [.i32])
      [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body))
    (metadata : PrimitiveSourceMetadata) (effects : AssemblyLisp.PrimitiveEffects)
    (before after : SourceNames) (st out : AssemblyLisp.EvalState)
    (arguments environment quoted value rest result : Ptr) (quoteIndex : Nat)
    (events : List X86.BiosEvent) (readCost : Nat) (ceiling : EvaluationCeiling)
    (index : Nat) (node : AssemblyLisp.fetch st (.cell index)=some (.atom 23,arguments))
    (different : arguments≠.atom 0)
    (found : AssemblyLisp.fetch st arguments=some (.cell quoteIndex,.atom 0))
    (quote : AssemblyLisp.fetch st (.cell quoteIndex)=some (.atom 12,quoted))
    (selected : AssemblyLisp.fetch st quoted=some (value,rest))
    (oldEnvironment : OldPtr st.data.next environment) (oldValue : OldPtr st.data.next value)
    (allocationBound : st.data.next+1≤ceiling.heap)
    (read : NamedReadCost metadata (AssemblyLisp.alloc st value (.atom 0)) (.cell st.data.next) value environment
      out result events readCost before after)
    (heapBound : out.data.next≤ceiling.heap) (atomBound : after.finish≤ceiling.atoms)
    (below : ∀ symbol p q,st.atomicFields symbol=some (p,q) → symbol+3<before.finish) :
    ∀ (actual : AssemblyLisp.EvalState) (sigma : Nat → Nat) (fuel : Nat) (steps pending hits : I32)
      (s : StoreRecord) (m : Memory) (caller : Frame) (w : HostWorld) (dynamic : List (Nat × List X86.Byte)),
      PairedEvaluationState st actual sigma before →
      RawRecordExactEvaluationInputs env bounds actual events (1+(4+(readCost+1))) ceiling before
        fuel steps pending hits s caller m w dynamic → fuel=1+(4+(readCost+1)) →
      PairedOrdinaryCollectorAbortResult env bounds b st out sigma after index environment result
        events (1+(4+(readCost+1))) ceiling steps s caller m w := by
  have valueList : AssemblyLisp.fetch (AssemblyLisp.alloc st value (.atom 0)) (.cell st.data.next)=some (value,.atom 0) := by
    simp [AssemblyLisp.fetch,AssemblyLisp.alloc,Lisp.alloc,write]
  have readIH:=paired_precise_evaluation_frozen_read env bounds b read (symbol:=23) (by rfl) valueList
    ceiling heapBound atomBound below
  simpa only [List.nil_append] using
    paired_precise_ordinary_collector_zero_abort env bounds b abort profile address binding closure before before after
      st (AssemblyLisp.alloc st value (.atom 0)) out (.atom 23) arguments environment (.cell st.data.next) result [] events
      index node (by decide) (by decide) 4 (readCost+1) ceiling (by trivial) oldEnvironment
      (by simp [AssemblyLisp.alloc,Lisp.alloc]) (SourceWorldEffects.refl st.world)
      (paired_precise_evlis_single_quote env bounds b before effects st arguments environment quoted value rest quoteIndex
        ceiling different found quote selected oldEnvironment oldValue allocationBound) readIH

/-- The current READ-prefix state is retained while failure propagates from
its full ordinary Eval22 head into real Evlis17; tail and alloc12 never resume. -/
def PairedEvlisReadAbortResult (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (source out : AssemblyLisp.EvalState) (sigma : Nat → Nat) (after : SourceNames)
    (arguments environment head : Ptr) (events : List X86.BiosEvent) (headCost : Nat) (ceiling : EvaluationCeiling)
    (steps : I32) (s : StoreRecord) (caller : Frame) (m : Memory) (w : HostWorld) : Prop :=
  ∃ actual tau actions s' m' w' pending' hits' dynamic' code hole,
    PairedEvaluationState out actual tau after ∧ SavedPairMap source.data.next sigma tau ∧
    RawRecordEvaluationState env bounds actual after 0 (steps+BitVec.ofNat 32 (1+headCost))
      pending' hits' s' m' dynamic' ∧ actual.data.next≤ceiling.heap ∧ after.finish≤ceiling.atoms ∧
    Encodable (mapPtr tau head) ∧ lengthMem m≤lengthMem m' ∧ EvaluationEffects w w' events ∧
    ScanInput w' out.world.keys ∧
    BrowserRun b actions ⟨s,caller,RepairedReader.evaluationCall 17 (mapPtr sigma arguments) (mapPtr sigma environment) caller,w⟩
      ⟨s',caller,code,w'⟩ ∧
    toVal code=some (.callHostV (.tf [.i32,.i32] []) (.hostfuncidx 4) [.int32 1,.int32 0] hole) ∧
    ∀ later final, BrowserRun b later ⟨s',caller,code,w'⟩ final → later=[] ∧ final=⟨s',caller,code,w'⟩

/-- Evlis17 executes its real head22 call, whose nonempty quoted-argument
original READ returns before collector/copy fuel abort. No child IH or future
failed execution is supplied. Every parent label/local, saved tail, alloc12
continuation, full READ-prefix heap/names/maps/counters and earlier I/O/input
are retained. Initial representation/liveness/protected/capacity duties remain. -/
theorem paired_precise_evlis_original_read_quote_head_abort (env : RepairedReader.EvaluatorRuntime)
    (bounds : ScanBounds) (b : HostBindings) (abort : EvaluatorAbortRuntime env)
    (profile : RepairedReader.EvaluatorCopyProfile env) (address : Nat)
    (binding : env.inst.funcs[16]?=some address)
    (closure : env.funcs[address]?=some (.funcNative env.inst (.tf [.i32,.i32] [.i32])
      [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body))
    (metadata : PrimitiveSourceMetadata) (effects : AssemblyLisp.PrimitiveEffects)
    (before after : SourceNames) (st out : AssemblyLisp.EvalState)
    (arguments environment quoted value rest result : Ptr) (quoteIndex : Nat)
    (events : List X86.BiosEvent) (readCost : Nat) (ceiling : EvaluationCeiling)
    (index : Nat) (node : AssemblyLisp.fetch st (.cell index)=some (.atom 23,arguments))
    (different : arguments≠.atom 0)
    (found : AssemblyLisp.fetch st arguments=some (.cell quoteIndex,.atom 0))
    (quote : AssemblyLisp.fetch st (.cell quoteIndex)=some (.atom 12,quoted))
    (selected : AssemblyLisp.fetch st quoted=some (value,rest))
    (oldEnvironment : OldPtr st.data.next environment) (oldValue : OldPtr st.data.next value)
    (allocationBound : st.data.next+1≤ceiling.heap)
    (read : NamedReadCost metadata (AssemblyLisp.alloc st value (.atom 0)) (.cell st.data.next) value environment
      out result events readCost before after)
    (heapBound : out.data.next≤ceiling.heap) (atomBound : after.finish≤ceiling.atoms)
    (below : ∀ symbol p q,st.atomicFields symbol=some (p,q) → symbol+3<before.finish)
    (parentArgs savedTail : Ptr) (parentDifferent : parentArgs≠.atom 0)
    (parentFound : AssemblyLisp.fetch st parentArgs=some (.cell index,savedTail)) :
    ∀ (actual : AssemblyLisp.EvalState) (sigma : Nat → Nat) (fuel : Nat) (steps pending hits : I32)
      (s : StoreRecord) (m : Memory) (caller : Frame) (w : HostWorld) (dynamic : List (Nat × List X86.Byte)),
      PairedEvaluationState st actual sigma before →
      RawRecordExactEvaluationInputs env bounds actual events (1+(1+(4+(readCost+1)))) ceiling before
        fuel steps pending hits s caller m w dynamic → fuel=1+(1+(4+(readCost+1))) →
      PairedEvlisReadAbortResult env bounds b st out sigma after parentArgs environment result
        events (1+(4+(readCost+1))) ceiling steps s caller m w := by
  intro actual sigma fuel steps pending hits s m caller w dynamic paired inputs exhausted
  let s1:=scanTickStore env.toScanRuntime s fuel steps
  let f:=evlisSavedFrame env.inst (mapPtr sigma parentArgs) (mapPtr sigma environment)
    (.cell (sigma index)) (mapPtr sigma savedTail)
  have positive : 0<fuel := by omega
  have tickState : RawRecordEvaluationState env bounds actual before (fuel-1) (steps+1) pending hits s1 m dynamic :=
    ⟨inputs.state.runtime.afterTick positive,inputs.state.memory,inputs.state.nameMemory,
      inputs.state.pages,inputs.state.records,inputs.state.fields⟩
  have headInputs:=inputs.afterSilent tickState (EvaluationEffects.hit w 6)
    (used:=1) (childCost:=1+(4+(readCost+1))) (by omega) (childCaller:=f) rfl
  obtain ⟨actualFinal,tau,headActions,sFinal,mFinal,wFinal,pendingFinal,hitsFinal,dynamicFinal,abortCode,hole,
      pairedFinal,saved,finalState,heapBound,atomBound,resultEncoded,growth,effects,inputFinal,headRun,abortPending,_⟩:=
    paired_precise_eval_original_read_quote_collector_zero_abort env bounds b abort profile address binding closure
      metadata effects before after st out arguments environment quoted value rest result quoteIndex events readCost ceiling
      index node different found quote selected oldEnvironment oldValue allocationBound read heapBound atomBound below
      actual sigma (fuel-1) (steps+1) pending hits s1 m f (hitWorld w 6) dynamic paired headInputs (by omega)
  have stepsEq : steps+1+BitVec.ofNat 32 (1+(4+(readCost+1)))=
      steps+BitVec.ofNat 32 (1+(1+(4+(readCost+1)))) := by
    rw [BitVec.add_assoc,show (1:I32)=BitVec.ofNat 32 1 from rfl,←BitVec.ofNat_add]
  rw [stepsEq] at finalState
  let suffix:=toEList evlisAfterHead
  have source : abortCode=llfill hole [.callHost (.tf [.i32,.i32] []) (.hostfuncidx 4) [.int32 1,.int32 0]] :=
    (of_to_val _ _ abortPending).symm
  have pendingRest : toVal (abortCode++suffix)=some (.callHostV (.tf [.i32,.i32] []) (.hostfuncidx 4)
      [.int32 1,.int32 0] (llhAppend hole suffix)) := by
    rw [source,←llfill_append_suffix]
    exact to_of_val (.callHostV (.tf [.i32,.i32] []) (.hostfuncidx 4) [.int32 1,.int32 0] (llhAppend hole suffix))
  have finalPending:=abort_pending_native (abortCode++suffix) (llhAppend hole suffix) f pendingRest
  have actualFound:=paired_original_fetch paired.heap paired.included paired.atoms inputs.state parentFound
  have actualDifferent : mapPtr sigma parentArgs≠.atom 0 := abort_mapped_not_atom sigma parentDifferent
  obtain ⟨entryActions,entry⟩:=RepairedReader.evlis_head_call_prefix env actual fuel before.finish steps
    (BitVec.ofNat 32 actual.cache.toNat) pending (BitVec.ofNat 32 bounds.scratch) hits s m caller b w
    (mapPtr sigma parentArgs) (mapPtr sigma environment) (.cell (sigma index)) (mapPtr sigma savedTail)
    inputs.state.runtime inputs.state.memory positive inputs.instanceEq actualDifferent actualFound
  have complete:=browser_run_trans entry
    (browser_run_native (browser_run_label (browser_run_append headRun suffix) 1 []) caller 1)
  have finalEffects : EvaluationEffects w wFinal events := by
    simpa only [List.nil_append] using (EvaluationEffects.hit w 6).trans effects
  refine ⟨actualFinal,tau,entryActions++headActions,sFinal,mFinal,wFinal,pendingFinal,hitsFinal,dynamicFinal,
    [.local 1 f [.label 1 [] (abortCode++suffix)]],.local [] 1 f (.label [] 1 [] (llhAppend hole suffix) []) [],
    pairedFinal,saved,finalState,heapBound,atomBound,resultEncoded,growth,finalEffects,inputFinal,complete,finalPending,?_⟩
  intro later final run
  exact browser_abort_terminal b sFinal caller wFinal _ 1 0 _ finalPending run

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_ordinary_collector_zero_abort

#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_eval_original_read_quote_collector_zero_abort

#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evlis_original_read_quote_head_abort
