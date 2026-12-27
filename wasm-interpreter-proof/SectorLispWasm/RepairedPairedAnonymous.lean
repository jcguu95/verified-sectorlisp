import SectorLispWasm.RepairedPairedEvaluationSimulation
import SectorLispWasm.RepairedRawEvaluationAnonymous
import SectorLisp.EvalHeap

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm

/-- Source liveness and a filled original heap supply the mapped environment's
actual encoding. No encoded relocated pointer is assumed as an extra premise. -/
theorem paired_live_pointer_encoded {env : RepairedReader.EvaluatorRuntime} {bounds : ScanBounds}
    {left right : AssemblyLisp.EvalState} {names : SourceNames} {sigma : Nat → Nat}
    {fuel : Nat} {steps pending hits : I32} {s : StoreRecord} {m : Memory}
    {dynamic : List (Nat × List X86.Byte)} (paired : HeapPairing left.data right.data sigma)
    (valid : HeapInvariant left.data.heap left.data.next)
    (actual : RawRecordEvaluationState env bounds right names fuel steps pending hits s m dynamic)
    {pointer : Ptr} (old : OldPtr left.data.next pointer) (encoded : Encodable pointer) :
    Encodable (mapPtr sigma pointer) := by
  cases pointer with
  | atom symbol => exact encoded
  | cell address =>
    obtain ⟨p,q,found⟩:=valid.filled address old
    have target : AssemblyLisp.fetch right (.cell (sigma address))=some (mapPtr sigma p,mapPtr sigma q) :=
      (paired.fields address p q).mp found
    exact (actual.memory.fetch_encoded target).1

/-- Binding changes data without changing atomic records. CURRENT source
fetches use the completed binding heap pairing and the initial raw record view;
no future raw machine state is needed to transport them. -/
theorem paired_original_fetch_changed_data {env : RepairedReader.EvaluatorRuntime} {bounds : ScanBounds}
    {left right : AssemblyLisp.EvalState} {leftData rightData : Lisp.State}
    {names : SourceNames} {sigma : Nat → Nat} {fuel : Nat} {steps pending hits : I32}
    {s : StoreRecord} {m : Memory} {dynamic : List (Nat × List X86.Byte)}
    (paired : HeapPairing leftData rightData sigma)
    (included : PartialFieldLift.Included left names) (atoms : AtomFields left)
    (actual : RawRecordEvaluationState env bounds right names fuel steps pending hits s m dynamic)
    {pointer p q : Ptr}
    (found : AssemblyLisp.fetch {left with data:=leftData} pointer=some (p,q)) :
    AssemblyLisp.fetch {right with data:=rightData} (mapPtr sigma pointer)=some (mapPtr sigma p,mapPtr sigma q) := by
  cases pointer with
  | atom symbol => exact paired_original_atomic_fields included atoms actual symbol p q found
  | cell address => exact (paired.fields address p q).mp found

/-- Anonymous Apply transports finite original Pairlis, performs actual binding
and CURRENT body fetches, then consumes the SAME general paired Eval child IH.
Full final heap/map, caller return, resources and observations are retained.
Original heap validity/liveness and binding capacity remain explicit duties. -/
theorem paired_evaluation_anonymous (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings) (before after : SourceNames)
    (st out : AssemblyLisp.EvalState) (bindingOut : Lisp.State) (address : Nat)
    (arguments environment tag functionTail parameters savedBodyTail extended ignored bodyTail body bodyRest result : Ptr)
    (events : List X86.BiosEvent) (bindingCost childCost : Nat) (ceiling : EvaluationCeiling)
    (found : AssemblyLisp.fetch st (.cell address)=some (tag,functionTail))
    (tailFound : AssemblyLisp.fetch st functionTail=some (parameters,savedBodyTail))
    (binding : PairlisCost st.data parameters arguments environment bindingOut extended bindingCost)
    (current : AssemblyLisp.fetch {st with data:=bindingOut} functionTail=some (ignored,bodyTail))
    (bodyFound : AssemblyLisp.fetch {st with data:=bindingOut} bodyTail=some (body,bodyRest))
    (bindingBound : bindingOut.next≤ceiling.heap) (encoded : Encodable environment)
    (valid : HeapInvariant st.data.heap st.data.next) (oldEnvironment : OldPtr st.data.next environment)
    (child : PairedEvaluationSimulation env bounds b {st with data:=bindingOut} out before after result events childCost ceiling
      (fun sigma => RepairedReader.evaluationCall 22 (mapPtr sigma body) (mapPtr sigma extended))) :
    PairedEvaluationSimulation env bounds b st out before after result events (1+bindingCost+childCost) ceiling
      (fun sigma => RepairedReader.applyCall (.cell (sigma address)) (mapPtr sigma arguments) (mapPtr sigma environment)) := by
  intro actual sigma fuel steps pending hits s m caller w dynamic paired inputs
  obtain ⟨actualBinding,targetBinding,bindingPair⟩:=heap_pairing_pairlis binding paired.heap
  have targetFound:=paired_original_fetch paired.heap paired.included paired.atoms inputs.state found
  have targetTailFound:=paired_original_fetch paired.heap paired.included paired.atoms inputs.state tailFound
  have targetCurrent:=paired_original_fetch_changed_data bindingPair paired.included paired.atoms inputs.state current
  have targetBodyFound:=paired_original_fetch_changed_data bindingPair paired.included paired.atoms inputs.state bodyFound
  have targetEncoded:=paired_live_pointer_encoded paired.heap valid inputs.state oldEnvironment encoded
  have targetBound : actualBinding.next≤ceiling.heap := by rw [←bindingPair.nextEq];exact bindingBound
  have bindingPaired : PairedEvaluationState {st with data:=bindingOut} {actual with data:=actualBinding} sigma before :=
    ⟨bindingPair,paired.cache,paired.world,paired.included,paired.atoms⟩
  let used:=1+bindingCost
  let f:=RepairedReader.applyAnonymousBoundFrame env.inst (sigma address) (mapPtr sigma arguments) (mapPtr sigma environment) (mapPtr sigma functionTail) (mapPtr sigma parameters) (mapPtr sigma extended)
  let rest:=toEList RepairedReader.applyAfterAnonymous
  obtain ⟨prefixActions,sChild,mChild,wChild,prefixRun,returned,represented,bodyEncoded,extendedEncoded,
      childNames,childPages,prefixGrowth,silent,frame,bytes⟩:=
    RepairedReader.apply_anonymous_binding env bounds actual actualBinding (sigma address) (mapPtr sigma arguments)
      (mapPtr sigma environment) (mapPtr sigma tag) (mapPtr sigma functionTail) (mapPtr sigma parameters)
      (mapPtr sigma savedBodyTail) (mapPtr sigma extended) (mapPtr sigma ignored) (mapPtr sigma bodyTail)
      (mapPtr sigma body) (mapPtr sigma bodyRest) bindingCost targetFound targetTailFound targetBinding targetCurrent targetBodyFound
      fuel before.finish steps (BitVec.ofNat 32 actual.cache.toNat) pending hits s m caller b w dynamic
      inputs.state.runtime inputs.state.memory inputs.state.nameMemory inputs.state.pages inputs.limits.heapLayout
      (Nat.le_trans targetBound inputs.heapSpace) targetEncoded (by have enough:=inputs.enough; omega) inputs.instanceEq
  have childState : RawRecordEvaluationState env bounds {actual with data:=actualBinding} before (fuel-used)
      (steps+BitVec.ofNat 32 used) pending hits sChild mChild dynamic :=
    ⟨returned,represented,childNames,childPages,inputs.state.records,inputs.state.fields⟩
  have output : wChild.output=w.output := by simpa using silent.output
  have eventsEq : wChild.events=w.events := by simpa using silent.events
  have childInputs : RawRecordEvaluationInputs env bounds {actual with data:=actualBinding} events childCost ceiling before
      (fuel-used) (steps+BitVec.ofNat 32 used) pending hits sChild f mChild wChild dynamic := by
    have enough:=inputs.enough
    refine ⟨childState,inputs.limits,targetBound,inputs.heapSpace,inputs.atomBound,inputs.atomSpace,
      inputs.queueBound,by dsimp [used]; omega,rfl,
      silent.remainingInput inputs.input (by simp),inputs.valid,silent.mutations.trans inputs.noMutations,?_,?_⟩
    · rw [output]; exact inputs.outputRoom
    · rw [eventsEq]; exact inputs.eventRoom
  obtain ⟨actualFinal,tau,pairedFinal,saved,childActions,sFinal,mFinal,wFinal,pendingFinal,hitsFinal,dynamicFinal,
      childRun,finalState,heapBound,atomBound,resultEncoded,childGrowth,effects,inputFinal⟩:=
    child {actual with data:=actualBinding} sigma (fuel-used) (steps+BitVec.ofNat 32 used) pending hits sChild mChild f wChild dynamic bindingPaired childInputs
  have wrapped:=browser_run_native (browser_run_label
    (browser_run_append (browser_run_label (browser_run_append childRun [.basic .return_]) 0 []) rest) 1 []) caller 1
  have returnedRun:=BrowserRun.tail (browser_run_trans prefixRun wrapped)
    (.internal (copy_atom_return sFinal caller f (runtimeWord (mapPtr tau result)) rest))
  have fuelEq : fuel-used-childCost=fuel-(1+bindingCost+childCost) := by dsimp [used]; omega
  have stepsEq : steps+BitVec.ofNat 32 used+BitVec.ofNat 32 childCost=
      steps+BitVec.ofNat 32 (1+bindingCost+childCost) := by
    rw [BitVec.add_assoc,←BitVec.ofNat_add]
  rw [fuelEq,stepsEq] at finalState
  have fullEffects : EvaluationEffects w wFinal events := by
    simpa only [List.nil_append] using silent.trans effects
  obtain ⟨count,_,allocated⟩:=pairlis_cost_allocation_count binding
  have frontier : st.data.next≤bindingOut.next := by omega
  refine ⟨actualFinal,tau,pairedFinal,saved_pair_map_mono frontier saved,?_⟩
  exact ⟨_,sFinal,mFinal,wFinal,pendingFinal,hitsFinal,dynamicFinal,returnedRun,
    finalState,heapBound,atomBound,resultEncoded,Nat.le_trans prefixGrowth childGrowth,fullEffects,inputFinal⟩


end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_live_pointer_encoded
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_original_fetch_changed_data
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_evaluation_anonymous
