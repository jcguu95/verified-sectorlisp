import SectorLispWasm.RepairedPairedEvconPredicatePrintTailHostFailure
import SectorLispWasm.RepairedEvalCondControl

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm
set_option maxHeartbeats 4000000

/-- Full actual Eval22 tick/current ORIGINAL COND node/native21/dynamic11/hit3
constructs its guardless Evcon18 predicate and the original QUOTE/PRINT successful
head then dotted atomic-tail host fault. No Evcon/failed-body/head IH or future
target run/failure/successor state; all raw states, maps, exact counters, earlier
I/O and nested label0/return/dynamic/native callers stay suspended. -/
theorem paired_precise_conditional_predicate_quote_print_dotted_tail_host_limit_failure
    (env : RepairedReader.CurrentEvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (printer : ListRuntime) (bindings : RepairedReader.EvaluatorPrintBindings env.toEvaluatorRuntime printer)
    (names : SourceNames) (effects : AssemblyLisp.PrimitiveEffects) (st : AssemblyLisp.EvalState)
    (index : Nat) (arguments environment quoted rest head : Ptr) (quoteIndex valueIndex offset : Nat)
    (cellFound : st.data.heap valueIndex=some (head,.atom offset)) (tailDifferent : offset≠0) (ceiling : EvaluationCeiling)
    (node : AssemblyLisp.fetch st (.cell index)=some (.atom 28,arguments))
    (different : arguments≠.atom 0)
    (found : AssemblyLisp.fetch st arguments=some (.cell quoteIndex,.atom 0))
    (quote : AssemblyLisp.fetch st (.cell quoteIndex)=some (.atom 12,quoted))
    (selected : AssemblyLisp.fetch st quoted=some (.cell valueIndex,rest))
    (oldEnvironment : OldPtr st.data.next environment) (oldValue : OldPtr st.data.next (.cell valueIndex)) (allocationBound : st.data.next+1≤ceiling.heap)
    (middle : AssemblyPrinter.PrintRegisters) (headRequests : List X86.TeletypeRequest) (headCost : Nat)
    (headSource : PrintObjectCost browserPrintContext (AssemblyLisp.alloc st (.cell valueIndex) (.atom 0)) names.spelling head
      (AssemblyPrinter.putCharacter ⟨28,X86.encodePtr environment⟩ 40) middle headRequests headCost)
    (printed : List X86.Byte) (byte : X86.Byte) (tailName : List X86.Byte)
    (spelling : names.spelling offset=some (printed++byte::tailName)) (event : Bool)
    (clauses oldClause oldTail payload : Ptr)
    (clauseNode : AssemblyLisp.fetch st clauses=some (oldClause,oldTail))
    (testNode : AssemblyLisp.fetch st oldClause=some (.cell index,payload))
    (condIndex : Nat) (condNode : AssemblyLisp.fetch st (.cell condIndex)=some (.atom 18,clauses))
    (actual : AssemblyLisp.EvalState) (sigma : Nat → Nat) (fuel : Nat) (steps pending hits : I32)
    (s : StoreRecord) (m : Memory) (caller : Frame) (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (paired : PairedEvaluationState st actual sigma names)
    (inputs : RawRecordExactEvaluationInputs env.toEvaluatorRuntime bounds actual [] 7 ceiling names
      fuel steps pending hits s caller m w dynamic)
    (enough : 7+headCost+3+(printed.length+2)≤fuel)
    (outputRoom : w.output.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+headRequests.length+1+
      (AssemblyPrinter.nameRequests browserPrintContext printed).length+
      (if event then 1 else 0)≤262144)
    (eventRoom : w.events.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+headRequests.length+1+
      (AssemblyPrinter.nameRequests browserPrintContext printed).length≤524288)
    (full : if event then 524288≤w.events.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+
        headRequests.length+1+(AssemblyPrinter.nameRequests browserPrintContext printed).length
      else 262144≤w.output.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+
        headRequests.length+1+(AssemblyPrinter.nameRequests browserPrintContext printed).length) :
    PairedEnclosingPrintTailHostFaultResult env.toEvaluatorRuntime bounds b printer st (AssemblyLisp.alloc st (.cell valueIndex) (.atom 0))
      sigma names (RepairedReader.evaluationCall 22 (.cell (sigma condIndex)) (mapPtr sigma environment) caller)
      [] headRequests headCost printed byte event true 7 fuel ceiling steps s caller m w := by
  let runtime : RepairedReader.EvaluatorRuntime:=env.toEvaluatorRuntime
  have actualCondNode : AssemblyLisp.fetch actual (.cell (sigma condIndex))=some (.atom 18,mapPtr sigma clauses) := by
    simpa only [mapPtr] using paired_original_fetch paired.heap paired.included paired.atoms inputs.state condNode
  let f:=RepairedReader.evalCellFrame runtime.inst (sigma condIndex) (mapPtr sigma environment)
  let ready:=setLocalFrame f 2 (.int32 (copyIndex (runtimeWord (.cell (sigma condIndex)))))
  let d:=RepairedReader.dynamicFieldsFrame runtime.inst (.cell (sigma condIndex)) (mapPtr sigma environment) (.atom 18) (mapPtr sigma clauses)
  let suffix:=toEList RepairedReader.dynamicAfterCond
  let s1:=scanTickStore runtime.toScanRuntime s fuel steps
  let s2:=writeGlobal s1 11 {runtime.dynamicTemplate with val:=.int32 hits} (.int32 (hits+1))
  have positive : 0<fuel := by have enough:=inputs.enough; omega
  have tickState:=inputs.state.runtime.afterTick positive
  have native:=RepairedReader.read_native_tick_entry inputs.state.runtime.toReadRuntimeState positive caller inputs.instanceEq
    22 runtime.evalAddress [.i32,.i32] [.i32] [.int32 (runtimeWord (.cell (sigma condIndex))),.int32 (runtimeWord (mapPtr sigma environment))]
    (EvalBody.nilCheck 0++EvalBody.evalRest) runtime.evalBinding runtime.evalClosure rfl
  have entered : ReduceTrans (s,caller,RepairedReader.evaluationCall 22 (.cell (sigma condIndex)) (mapPtr sigma environment) caller)
      (s1,caller,[.local 1 f [.label 1 [] (toEList (EvalBody.nilCheck 0++EvalBody.evalRest))]]) := by
    simpa [RepairedReader.evaluationCall,s1,f,vToEList,nZeros,RepairedReader.evalCellFrame,const32,Int.zero,bitzero] using native
  obtain ⟨_,entryRun,_⟩:=browser_run_of_reduceTrans entered b w
  have cell:=RepairedReader.eval_cell_after_tick runtime actual (fuel-1) names.finish (steps+1) (BitVec.ofNat 32 actual.cache.toNat)
    pending (BitVec.ofNat 32 bounds.scratch) hits s1 m (sigma condIndex) (mapPtr sigma environment) (.atom 18) (mapPtr sigma clauses)
    tickState inputs.state.memory actualCondNode
  obtain ⟨_,cellRun,_⟩:=browser_run_of_reduceTrans cell b w
  obtain ⟨_,condPrefix⟩:=RepairedReader.dynamic_cond_call_prefix runtime actual (fuel-1) names.finish (steps+1)
    (BitVec.ofNat 32 actual.cache.toNat) pending (BitVec.ofNat 32 bounds.scratch) hits s1 m ready b w
    (.cell (sigma condIndex)) (mapPtr sigma environment) (mapPtr sigma clauses) tickState inputs.state.memory (by simp [ready,f,setLocalFrame,RepairedReader.evalCellFrame]) actualCondNode
  have childState : RawRecordEvaluationState runtime bounds actual names (fuel-1) (steps+BitVec.ofNat 32 1)
      pending (hits+1) s2 m dynamic :=
    ⟨tickState.afterDynamic,inputs.state.memory,inputs.state.nameMemory,inputs.state.pages,inputs.state.records,inputs.state.fields⟩
  have childInputs:=inputs.afterSilent childState (EvaluationEffects.hit w 3)
    (used:=1) (childCost:=6) (by omega) (childCaller:=d) rfl
  have evcon:=paired_precise_evcon_predicate_quote_print_dotted_tail_host_limit_failure env bounds b printer bindings names effects st index arguments environment quoted rest head quoteIndex valueIndex offset cellFound tailDifferent ceiling node different found quote selected oldEnvironment oldValue allocationBound
    middle headRequests headCost headSource printed byte tailName spelling event clauses oldClause oldTail payload clauseNode testNode
    actual sigma (fuel-1) (steps+BitVec.ofNat 32 1) pending (hits+1) s2 m d (hitWorld w 3) dynamic paired childInputs (by omega)
    (by simpa only [hitWorld] using outputRoom) (by simpa only [hitWorld] using eventRoom) (by simpa only [hitWorld] using full)
  obtain ⟨actual1,tau,s1,m1,w1,pending1,hits1,dynamic1,paired1,saved1,state1,heap1,atoms1,growth1,effects1,input1,
    sHead,wHead,headState,headEffects,combined,headFrame,faultState,faultFrame,failed⟩:=evcon
  have dynamicFault:=((((failed.append [.basic .return_]).label 0 []).append suffix).label 1 []).native ready 1
  have body:=(dynamicFault.before condPrefix).before cellRun
  have wrapped:=((body.label 1 []).native caller 1).before entryRun
  have fuelEq : fuel-1-6=fuel-7 := by omega
  have stepsEq : steps+BitVec.ofNat 32 1+BitVec.ofNat 32 6=steps+BitVec.ofNat 32 7 := by
    rw [BitVec.add_assoc,←BitVec.ofNat_add]
  rw [fuelEq,stepsEq] at state1 headState faultState faultFrame wrapped
  have fullEffects:=(EvaluationEffects.hit w 3).trans effects1
  have combinedEffects:=(EvaluationEffects.hit w 3).trans combined
  simp only [List.nil_append] at fullEffects combinedEffects
  exact ⟨actual1,tau,s1,m1,w1,pending1,hits1,dynamic1,paired1,saved1,state1,heap1,atoms1,growth1,fullEffects,input1,
    sHead,wHead,headState,headEffects,combinedEffects,headFrame,faultState,faultFrame,wrapped⟩

/-- Full actual Eval22 tick/current ORIGINAL COND node/native21/dynamic11/hit3
constructs its guardless Evcon18 predicate and the original QUOTE/PRINT successful
head then cons atomic-tail host fault. No Evcon/failed-body/head IH or future
target run/failure/successor state; all raw states, maps, exact counters, earlier
I/O and nested label0/return/dynamic/native callers stay suspended. -/
theorem paired_precise_conditional_predicate_quote_print_cons_tail_host_limit_failure
    (env : RepairedReader.CurrentEvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (printer : ListRuntime) (bindings : RepairedReader.EvaluatorPrintBindings env.toEvaluatorRuntime printer)
    (names : SourceNames) (effects : AssemblyLisp.PrimitiveEffects) (st : AssemblyLisp.EvalState)
    (index : Nat) (arguments environment quoted rest head : Ptr) (quoteIndex valueIndex tailIndex offset : Nat) (cellTail : Ptr)
    (cellFound : st.data.heap valueIndex=some (head,.cell tailIndex))
    (tailFound : (AssemblyLisp.alloc st (.cell valueIndex) (.atom 0)).data.heap tailIndex=some (.atom offset,cellTail)) (ceiling : EvaluationCeiling)
    (node : AssemblyLisp.fetch st (.cell index)=some (.atom 28,arguments))
    (different : arguments≠.atom 0)
    (found : AssemblyLisp.fetch st arguments=some (.cell quoteIndex,.atom 0))
    (quote : AssemblyLisp.fetch st (.cell quoteIndex)=some (.atom 12,quoted))
    (selected : AssemblyLisp.fetch st quoted=some (.cell valueIndex,rest))
    (oldEnvironment : OldPtr st.data.next environment) (oldValue : OldPtr st.data.next (.cell valueIndex)) (allocationBound : st.data.next+1≤ceiling.heap)
    (middle : AssemblyPrinter.PrintRegisters) (headRequests : List X86.TeletypeRequest) (headCost : Nat)
    (headSource : PrintObjectCost browserPrintContext (AssemblyLisp.alloc st (.cell valueIndex) (.atom 0)) names.spelling head
      (AssemblyPrinter.putCharacter ⟨28,X86.encodePtr environment⟩ 40) middle headRequests headCost)
    (printed : List X86.Byte) (byte : X86.Byte) (tailName : List X86.Byte)
    (spelling : names.spelling offset=some (printed++byte::tailName)) (event : Bool)
    (clauses oldClause oldTail payload : Ptr)
    (clauseNode : AssemblyLisp.fetch st clauses=some (oldClause,oldTail))
    (testNode : AssemblyLisp.fetch st oldClause=some (.cell index,payload))
    (condIndex : Nat) (condNode : AssemblyLisp.fetch st (.cell condIndex)=some (.atom 18,clauses))
    (actual : AssemblyLisp.EvalState) (sigma : Nat → Nat) (fuel : Nat) (steps pending hits : I32)
    (s : StoreRecord) (m : Memory) (caller : Frame) (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (paired : PairedEvaluationState st actual sigma names)
    (inputs : RawRecordExactEvaluationInputs env.toEvaluatorRuntime bounds actual [] 7 ceiling names
      fuel steps pending hits s caller m w dynamic)
    (enough : 7+headCost+3+(printed.length+3)≤fuel)
    (outputRoom : w.output.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+headRequests.length+1+
      (AssemblyPrinter.nameRequests browserPrintContext printed).length+
      (if event then 1 else 0)≤262144)
    (eventRoom : w.events.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+headRequests.length+1+
      (AssemblyPrinter.nameRequests browserPrintContext printed).length≤524288)
    (full : if event then 524288≤w.events.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+
        headRequests.length+1+(AssemblyPrinter.nameRequests browserPrintContext printed).length
      else 262144≤w.output.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+
        headRequests.length+1+(AssemblyPrinter.nameRequests browserPrintContext printed).length) :
    PairedEnclosingPrintTailHostFaultResult env.toEvaluatorRuntime bounds b printer st (AssemblyLisp.alloc st (.cell valueIndex) (.atom 0))
      sigma names (RepairedReader.evaluationCall 22 (.cell (sigma condIndex)) (mapPtr sigma environment) caller)
      [] headRequests headCost printed byte event false 7 fuel ceiling steps s caller m w := by
  let runtime : RepairedReader.EvaluatorRuntime:=env.toEvaluatorRuntime
  have actualCondNode : AssemblyLisp.fetch actual (.cell (sigma condIndex))=some (.atom 18,mapPtr sigma clauses) := by
    simpa only [mapPtr] using paired_original_fetch paired.heap paired.included paired.atoms inputs.state condNode
  let f:=RepairedReader.evalCellFrame runtime.inst (sigma condIndex) (mapPtr sigma environment)
  let ready:=setLocalFrame f 2 (.int32 (copyIndex (runtimeWord (.cell (sigma condIndex)))))
  let d:=RepairedReader.dynamicFieldsFrame runtime.inst (.cell (sigma condIndex)) (mapPtr sigma environment) (.atom 18) (mapPtr sigma clauses)
  let suffix:=toEList RepairedReader.dynamicAfterCond
  let s1:=scanTickStore runtime.toScanRuntime s fuel steps
  let s2:=writeGlobal s1 11 {runtime.dynamicTemplate with val:=.int32 hits} (.int32 (hits+1))
  have positive : 0<fuel := by have enough:=inputs.enough; omega
  have tickState:=inputs.state.runtime.afterTick positive
  have native:=RepairedReader.read_native_tick_entry inputs.state.runtime.toReadRuntimeState positive caller inputs.instanceEq
    22 runtime.evalAddress [.i32,.i32] [.i32] [.int32 (runtimeWord (.cell (sigma condIndex))),.int32 (runtimeWord (mapPtr sigma environment))]
    (EvalBody.nilCheck 0++EvalBody.evalRest) runtime.evalBinding runtime.evalClosure rfl
  have entered : ReduceTrans (s,caller,RepairedReader.evaluationCall 22 (.cell (sigma condIndex)) (mapPtr sigma environment) caller)
      (s1,caller,[.local 1 f [.label 1 [] (toEList (EvalBody.nilCheck 0++EvalBody.evalRest))]]) := by
    simpa [RepairedReader.evaluationCall,s1,f,vToEList,nZeros,RepairedReader.evalCellFrame,const32,Int.zero,bitzero] using native
  obtain ⟨_,entryRun,_⟩:=browser_run_of_reduceTrans entered b w
  have cell:=RepairedReader.eval_cell_after_tick runtime actual (fuel-1) names.finish (steps+1) (BitVec.ofNat 32 actual.cache.toNat)
    pending (BitVec.ofNat 32 bounds.scratch) hits s1 m (sigma condIndex) (mapPtr sigma environment) (.atom 18) (mapPtr sigma clauses)
    tickState inputs.state.memory actualCondNode
  obtain ⟨_,cellRun,_⟩:=browser_run_of_reduceTrans cell b w
  obtain ⟨_,condPrefix⟩:=RepairedReader.dynamic_cond_call_prefix runtime actual (fuel-1) names.finish (steps+1)
    (BitVec.ofNat 32 actual.cache.toNat) pending (BitVec.ofNat 32 bounds.scratch) hits s1 m ready b w
    (.cell (sigma condIndex)) (mapPtr sigma environment) (mapPtr sigma clauses) tickState inputs.state.memory (by simp [ready,f,setLocalFrame,RepairedReader.evalCellFrame]) actualCondNode
  have childState : RawRecordEvaluationState runtime bounds actual names (fuel-1) (steps+BitVec.ofNat 32 1)
      pending (hits+1) s2 m dynamic :=
    ⟨tickState.afterDynamic,inputs.state.memory,inputs.state.nameMemory,inputs.state.pages,inputs.state.records,inputs.state.fields⟩
  have childInputs:=inputs.afterSilent childState (EvaluationEffects.hit w 3)
    (used:=1) (childCost:=6) (by omega) (childCaller:=d) rfl
  have evcon:=paired_precise_evcon_predicate_quote_print_cons_tail_host_limit_failure env bounds b printer bindings names effects st index arguments environment quoted rest head quoteIndex valueIndex tailIndex offset cellTail cellFound tailFound ceiling node different found quote selected oldEnvironment oldValue allocationBound
    middle headRequests headCost headSource printed byte tailName spelling event clauses oldClause oldTail payload clauseNode testNode
    actual sigma (fuel-1) (steps+BitVec.ofNat 32 1) pending (hits+1) s2 m d (hitWorld w 3) dynamic paired childInputs (by omega)
    (by simpa only [hitWorld] using outputRoom) (by simpa only [hitWorld] using eventRoom) (by simpa only [hitWorld] using full)
  obtain ⟨actual1,tau,s1,m1,w1,pending1,hits1,dynamic1,paired1,saved1,state1,heap1,atoms1,growth1,effects1,input1,
    sHead,wHead,headState,headEffects,combined,headFrame,faultState,faultFrame,failed⟩:=evcon
  have dynamicFault:=((((failed.append [.basic .return_]).label 0 []).append suffix).label 1 []).native ready 1
  have body:=(dynamicFault.before condPrefix).before cellRun
  have wrapped:=((body.label 1 []).native caller 1).before entryRun
  have fuelEq : fuel-1-6=fuel-7 := by omega
  have stepsEq : steps+BitVec.ofNat 32 1+BitVec.ofNat 32 6=steps+BitVec.ofNat 32 7 := by
    rw [BitVec.add_assoc,←BitVec.ofNat_add]
  rw [fuelEq,stepsEq] at state1 headState faultState faultFrame wrapped
  have fullEffects:=(EvaluationEffects.hit w 3).trans effects1
  have combinedEffects:=(EvaluationEffects.hit w 3).trans combined
  simp only [List.nil_append] at fullEffects combinedEffects
  exact ⟨actual1,tau,s1,m1,w1,pending1,hits1,dynamic1,paired1,saved1,state1,heap1,atoms1,growth1,fullEffects,input1,
    sHead,wHead,headState,headEffects,combinedEffects,headFrame,faultState,faultFrame,wrapped⟩

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_conditional_predicate_quote_print_dotted_tail_host_limit_failure
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_conditional_predicate_quote_print_cons_tail_host_limit_failure
