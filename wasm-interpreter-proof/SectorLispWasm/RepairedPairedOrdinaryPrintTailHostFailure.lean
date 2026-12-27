import SectorLispWasm.RepairedPairedQuoteApplicationPrintTailHostFailure
import SectorLispWasm.RepairedPairedOrdinaryPrintCellHostFailure

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm

set_option maxHeartbeats 4000000

/-- All THREE raw stores and exact combined effects at the true ordinary Eval22
caller. The original Evlis output/pair-map and PRINT frames remain separate from
the host failure observation; no synthetic normal return is asserted. -/
def PairedOrdinaryPrintTailHostFaultResult (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (printer : ListRuntime) (source out : AssemblyLisp.EvalState) (sigma : Nat → Nat) (names : SourceNames)
    (index : Nat) (environment values : Ptr) (headRequests : List X86.TeletypeRequest)
    (headCost : Nat) (printed : List X86.Byte) (byte : X86.Byte) (event dotted : Bool)
    (cost fuel : Nat) (ceiling : EvaluationCeiling) (steps : I32)
    (s : StoreRecord) (caller : Frame) (m : Memory) (w : HostWorld) : Prop :=
  ∃ actual tau s1 m1 w1 pending1 hits1 dynamic1,
    PairedEvaluationState out actual tau names ∧ SavedPairMap source.data.next sigma tau ∧
    RawRecordEvaluationState env bounds actual names (fuel-cost) (steps+BitVec.ofNat 32 cost)
      pending1 hits1 s1 m1 dynamic1 ∧ actual.data.next≤ceiling.heap ∧ names.finish≤ceiling.atoms ∧
    lengthMem m≤lengthMem m1 ∧ EvaluationEffects w w1 [] ∧ ScanInput w1 out.world.keys ∧
    ∃ sHead wHead,
      RawRecordEvaluationState env bounds actual names (fuel-cost-(headCost+3))
        (steps+BitVec.ofNat 32 cost+BitVec.ofNat 32 (headCost+3)) pending1 hits1 sHead m1 dynamic1 ∧
      PrintEffects w1 wHead ((if values=.atom 0 then AssemblyPrinter.characterRequests browserPrintContext 13 else [])++
        (AssemblyPrinter.characterRequests browserPrintContext 40++headRequests)) ∧
      EvaluationEffects w wHead ([]++((if values=.atom 0 then AssemblyPrinter.characterRequests browserPrintContext 13 else [])++
        (AssemblyPrinter.characterRequests browserPrintContext 40++headRequests)).map X86.BiosEvent.teletype) ∧
      PrintStoreFrame s1 sHead ∧
      let fault:=nameHostFault event
        (printPrefixStore printer.toPrintRuntime sHead (fuel-cost-(headCost+3))
          (steps+BitVec.ofNat 32 cost+BitVec.ofNat 32 (headCost+3)) (printed.length+(if dotted then 2 else 3)))
        (nameWorld (hitWorld (characterWorld (hitWorld wHead (if dotted then 37 else 36))
          (extendedByte (if dotted then 249 else 32))) 34) printed) byte
      RawRecordEvaluationState env bounds actual names (fuel-cost-(headCost+3)-(printed.length+(if dotted then 2 else 3)))
        (steps+BitVec.ofNat 32 cost+BitVec.ofNat 32 (headCost+3)+BitVec.ofNat 32 (printed.length+(if dotted then 2 else 3)))
        pending1 hits1 fault.store m1 dynamic1 ∧
      PrintStoreFrame s1 fault.store ∧
      BrowserFailedExecution b ⟨s,caller,RepairedReader.evaluationCall 22 (mapPtr sigma (.cell index)) (mapPtr sigma environment) caller,w⟩ fault
/-- Full actual Eval22 tick/CAR-CDR/native21/dynamic11 constructs genuine
ORIGINAL QUOTE/NIL/alloc12 application20/Evlis, then ANY finite ORIGINAL PRINT
successful head and dotted atomic tail host failure. All THREE full raw
stores/paired heap-map/exact wrapping counters/earlier I/O/PRINT frames and all
Eval/application/collector/object/list/decoder contexts remain. No child/head
IH, future source/run/failure or successor raw state; original duties explicit. -/
theorem paired_precise_ordinary_quote_print_dotted_tail_host_limit_failure
    (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (printer : ListRuntime) (bindings : RepairedReader.EvaluatorPrintBindings env printer)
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
    (actual : AssemblyLisp.EvalState) (sigma : Nat → Nat) (fuel : Nat) (steps pending hits : I32)
    (s : StoreRecord) (m : Memory) (caller : Frame) (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (paired : PairedEvaluationState st actual sigma names)
    (inputs : RawRecordExactEvaluationInputs env bounds actual [] 5 ceiling names
      fuel steps pending hits s caller m w dynamic)
    (enough : 5+headCost+3+(printed.length+2)≤fuel)
    (outputRoom : w.output.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+headRequests.length+1+
      (AssemblyPrinter.nameRequests browserPrintContext printed).length+
      (if event then 1 else 0)≤262144)
    (eventRoom : w.events.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+headRequests.length+1+
      (AssemblyPrinter.nameRequests browserPrintContext printed).length≤524288)
    (full : if event then 524288≤w.events.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+
        headRequests.length+1+(AssemblyPrinter.nameRequests browserPrintContext printed).length
      else 262144≤w.output.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+
        headRequests.length+1+(AssemblyPrinter.nameRequests browserPrintContext printed).length) :
    PairedOrdinaryPrintTailHostFaultResult env bounds b printer st (AssemblyLisp.alloc st (.cell valueIndex) (.atom 0))
      sigma names index environment (.cell st.data.next) headRequests headCost printed byte event true 5 fuel ceiling steps s caller m w := by
  let f:=RepairedReader.evalCellFrame env.inst (sigma index) (mapPtr sigma environment)
  let ready:=setLocalFrame f 2 (.int32 (copyIndex (runtimeWord (.cell (sigma index)))))
  let d:=RepairedReader.dynamicFieldsFrame env.inst (.cell (sigma index)) (mapPtr sigma environment)
    (.atom 28) (mapPtr sigma arguments)
  let sTick:=scanTickStore env.toScanRuntime s fuel steps
  let sDynamic:=writeGlobal sTick 11 {env.dynamicTemplate with val:=.int32 hits} (.int32 (hits+1))
  have positive : 0<fuel := by omega
  have tickState:=inputs.state.runtime.afterTick positive
  have actualNode:=paired_original_fetch paired.heap paired.included paired.atoms inputs.state node
  have native:=RepairedReader.read_native_tick_entry inputs.state.runtime.toReadRuntimeState positive caller inputs.instanceEq
    22 env.evalAddress [.i32,.i32] [.i32]
    [.int32 (runtimeWord (.cell (sigma index))),.int32 (runtimeWord (mapPtr sigma environment))]
    (EvalBody.nilCheck 0++EvalBody.evalRest) env.evalBinding env.evalClosure rfl
  have entered : ReduceTrans (s,caller,RepairedReader.evaluationCall 22 (.cell (sigma index)) (mapPtr sigma environment) caller)
      (sTick,caller,[.local 1 f [.label 1 [] (toEList (EvalBody.nilCheck 0++EvalBody.evalRest))]]) := by
    simpa [RepairedReader.evaluationCall,sTick,f,vToEList,nZeros,RepairedReader.evalCellFrame,const32,Int.zero,bitzero] using native
  obtain ⟨_,entryRun,_⟩:=browser_run_of_reduceTrans entered b w
  have cell:=RepairedReader.eval_cell_after_tick env actual (fuel-1) names.finish (steps+1)
    (BitVec.ofNat 32 actual.cache.toNat) pending (BitVec.ofNat 32 bounds.scratch) hits sTick m (sigma index)
    (mapPtr sigma environment) (.atom 28) (mapPtr sigma arguments) tickState inputs.state.memory actualNode
  obtain ⟨_,cellRun,_⟩:=browser_run_of_reduceTrans cell b w
  have appPrefix:=RepairedReader.dynamic_application_call_prefix env actual (fuel-1) names.finish (steps+1)
    (BitVec.ofNat 32 actual.cache.toNat) pending (BitVec.ofNat 32 bounds.scratch) hits sTick m ready
    (.cell (sigma index)) (mapPtr sigma environment) (.atom 28) (mapPtr sigma arguments)
    tickState inputs.state.memory (by simp [ready,f,setLocalFrame,RepairedReader.evalCellFrame])
    actualNode (by decide) (by decide)
  obtain ⟨_,applicationEntry,_⟩:=browser_run_of_reduceTrans appPrefix b w
  have childState : RawRecordEvaluationState env bounds actual names (fuel-1) (steps+BitVec.ofNat 32 1)
      pending (hits+1) sDynamic m dynamic :=
    ⟨tickState.afterDynamic,inputs.state.memory,inputs.state.nameMemory,inputs.state.pages,inputs.state.records,inputs.state.fields⟩
  have childInputs:=inputs.afterSilent childState (EvaluationEffects.refl w)
    (used:=1) (childCost:=4) (by omega) (childCaller:=d) rfl
  have application:=paired_precise_application_quote_print_dotted_tail_host_limit_failure env bounds b printer bindings names effects st
    arguments environment quoted rest head quoteIndex valueIndex offset cellFound tailDifferent ceiling different found quote selected oldEnvironment oldValue allocationBound
    middle headRequests headCost headSource printed byte tailName spelling event actual sigma (fuel-1) (steps+BitVec.ofNat 32 1)
    pending (hits+1) sDynamic m d w dynamic paired childInputs (by omega) outputRoom eventRoom full
  obtain ⟨actual1,tau,s1,m1,w1,pending1,hits1,dynamic1,paired1,saved1,state1,heap1,atoms1,growth1,effects1,input1,
    sHead,wHead,headState,headEffects,combined,headFrame,faultState,faultFrame,failed⟩:=application
  have body:=((((failed.label 1 []).native ready 1).before applicationEntry).before cellRun)
  have wrapped:=((body.label 1 []).native caller 1).before entryRun
  have fuelEq : fuel-1-4=fuel-5 := by omega
  have stepsEq : steps+BitVec.ofNat 32 1+BitVec.ofNat 32 4=steps+BitVec.ofNat 32 5 := by
    rw [BitVec.add_assoc,←BitVec.ofNat_add]
  rw [fuelEq,stepsEq] at state1 headState faultState faultFrame wrapped
  exact ⟨actual1,tau,s1,m1,w1,pending1,hits1,dynamic1,paired1,saved1,state1,heap1,atoms1,growth1,effects1,input1,
    sHead,wHead,headState,headEffects,combined,headFrame,faultState,faultFrame,wrapped⟩

/-- Full actual Eval22 tick/CAR-CDR/native21/dynamic11 constructs genuine
ORIGINAL QUOTE/NIL/alloc12 application20/Evlis, then ANY finite ORIGINAL PRINT
successful head and cons atomic tail host failure. All THREE full raw
stores/paired heap-map/exact wrapping counters/earlier I/O/PRINT frames and all
Eval/application/collector/object/list/decoder contexts remain. No child/head
IH, future source/run/failure or successor raw state; original duties explicit. -/
theorem paired_precise_ordinary_quote_print_cons_tail_host_limit_failure
    (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (printer : ListRuntime) (bindings : RepairedReader.EvaluatorPrintBindings env printer)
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
    (actual : AssemblyLisp.EvalState) (sigma : Nat → Nat) (fuel : Nat) (steps pending hits : I32)
    (s : StoreRecord) (m : Memory) (caller : Frame) (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (paired : PairedEvaluationState st actual sigma names)
    (inputs : RawRecordExactEvaluationInputs env bounds actual [] 5 ceiling names
      fuel steps pending hits s caller m w dynamic)
    (enough : 5+headCost+3+(printed.length+3)≤fuel)
    (outputRoom : w.output.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+headRequests.length+1+
      (AssemblyPrinter.nameRequests browserPrintContext printed).length+
      (if event then 1 else 0)≤262144)
    (eventRoom : w.events.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+headRequests.length+1+
      (AssemblyPrinter.nameRequests browserPrintContext printed).length≤524288)
    (full : if event then 524288≤w.events.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+
        headRequests.length+1+(AssemblyPrinter.nameRequests browserPrintContext printed).length
      else 262144≤w.output.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+
        headRequests.length+1+(AssemblyPrinter.nameRequests browserPrintContext printed).length) :
    PairedOrdinaryPrintTailHostFaultResult env bounds b printer st (AssemblyLisp.alloc st (.cell valueIndex) (.atom 0))
      sigma names index environment (.cell st.data.next) headRequests headCost printed byte event false 5 fuel ceiling steps s caller m w := by
  let f:=RepairedReader.evalCellFrame env.inst (sigma index) (mapPtr sigma environment)
  let ready:=setLocalFrame f 2 (.int32 (copyIndex (runtimeWord (.cell (sigma index)))))
  let d:=RepairedReader.dynamicFieldsFrame env.inst (.cell (sigma index)) (mapPtr sigma environment)
    (.atom 28) (mapPtr sigma arguments)
  let sTick:=scanTickStore env.toScanRuntime s fuel steps
  let sDynamic:=writeGlobal sTick 11 {env.dynamicTemplate with val:=.int32 hits} (.int32 (hits+1))
  have positive : 0<fuel := by omega
  have tickState:=inputs.state.runtime.afterTick positive
  have actualNode:=paired_original_fetch paired.heap paired.included paired.atoms inputs.state node
  have native:=RepairedReader.read_native_tick_entry inputs.state.runtime.toReadRuntimeState positive caller inputs.instanceEq
    22 env.evalAddress [.i32,.i32] [.i32]
    [.int32 (runtimeWord (.cell (sigma index))),.int32 (runtimeWord (mapPtr sigma environment))]
    (EvalBody.nilCheck 0++EvalBody.evalRest) env.evalBinding env.evalClosure rfl
  have entered : ReduceTrans (s,caller,RepairedReader.evaluationCall 22 (.cell (sigma index)) (mapPtr sigma environment) caller)
      (sTick,caller,[.local 1 f [.label 1 [] (toEList (EvalBody.nilCheck 0++EvalBody.evalRest))]]) := by
    simpa [RepairedReader.evaluationCall,sTick,f,vToEList,nZeros,RepairedReader.evalCellFrame,const32,Int.zero,bitzero] using native
  obtain ⟨_,entryRun,_⟩:=browser_run_of_reduceTrans entered b w
  have cell:=RepairedReader.eval_cell_after_tick env actual (fuel-1) names.finish (steps+1)
    (BitVec.ofNat 32 actual.cache.toNat) pending (BitVec.ofNat 32 bounds.scratch) hits sTick m (sigma index)
    (mapPtr sigma environment) (.atom 28) (mapPtr sigma arguments) tickState inputs.state.memory actualNode
  obtain ⟨_,cellRun,_⟩:=browser_run_of_reduceTrans cell b w
  have appPrefix:=RepairedReader.dynamic_application_call_prefix env actual (fuel-1) names.finish (steps+1)
    (BitVec.ofNat 32 actual.cache.toNat) pending (BitVec.ofNat 32 bounds.scratch) hits sTick m ready
    (.cell (sigma index)) (mapPtr sigma environment) (.atom 28) (mapPtr sigma arguments)
    tickState inputs.state.memory (by simp [ready,f,setLocalFrame,RepairedReader.evalCellFrame])
    actualNode (by decide) (by decide)
  obtain ⟨_,applicationEntry,_⟩:=browser_run_of_reduceTrans appPrefix b w
  have childState : RawRecordEvaluationState env bounds actual names (fuel-1) (steps+BitVec.ofNat 32 1)
      pending (hits+1) sDynamic m dynamic :=
    ⟨tickState.afterDynamic,inputs.state.memory,inputs.state.nameMemory,inputs.state.pages,inputs.state.records,inputs.state.fields⟩
  have childInputs:=inputs.afterSilent childState (EvaluationEffects.refl w)
    (used:=1) (childCost:=4) (by omega) (childCaller:=d) rfl
  have application:=paired_precise_application_quote_print_cons_tail_host_limit_failure env bounds b printer bindings names effects st
    arguments environment quoted rest head quoteIndex valueIndex tailIndex offset cellTail cellFound tailFound ceiling different found quote selected oldEnvironment oldValue allocationBound
    middle headRequests headCost headSource printed byte tailName spelling event actual sigma (fuel-1) (steps+BitVec.ofNat 32 1)
    pending (hits+1) sDynamic m d w dynamic paired childInputs (by omega) outputRoom eventRoom full
  obtain ⟨actual1,tau,s1,m1,w1,pending1,hits1,dynamic1,paired1,saved1,state1,heap1,atoms1,growth1,effects1,input1,
    sHead,wHead,headState,headEffects,combined,headFrame,faultState,faultFrame,failed⟩:=application
  have body:=((((failed.label 1 []).native ready 1).before applicationEntry).before cellRun)
  have wrapped:=((body.label 1 []).native caller 1).before entryRun
  have fuelEq : fuel-1-4=fuel-5 := by omega
  have stepsEq : steps+BitVec.ofNat 32 1+BitVec.ofNat 32 4=steps+BitVec.ofNat 32 5 := by
    rw [BitVec.add_assoc,←BitVec.ofNat_add]
  rw [fuelEq,stepsEq] at state1 headState faultState faultFrame wrapped
  exact ⟨actual1,tau,s1,m1,w1,pending1,hits1,dynamic1,paired1,saved1,state1,heap1,atoms1,growth1,effects1,input1,
    sHead,wHead,headState,headEffects,combined,headFrame,faultState,faultFrame,wrapped⟩

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_ordinary_quote_print_dotted_tail_host_limit_failure
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_ordinary_quote_print_cons_tail_host_limit_failure
