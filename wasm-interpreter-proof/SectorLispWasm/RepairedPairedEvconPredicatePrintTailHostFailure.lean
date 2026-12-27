import SectorLispWasm.RepairedPairedEvlisPrintTailHostFailure
import SectorLispWasm.RepairedPairedPreciseEvcon

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm
set_option maxHeartbeats 4000000

/-- Actual guardless Evcon18 tick/current ORIGINAL clause/test fetches construct
its ordinary Eval22 predicate, genuine QUOTE/NIL/alloc12 and full PRINT successful
head then dotted tail host fault. No child/head IH or future target source/run/failure;
all THREE raw states/maps/counters/I/O and pending refetch/select/branches survive. -/
theorem paired_precise_evcon_predicate_quote_print_dotted_tail_host_limit_failure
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
    (actual : AssemblyLisp.EvalState) (sigma : Nat → Nat) (fuel : Nat) (steps pending hits : I32)
    (s : StoreRecord) (m : Memory) (caller : Frame) (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (paired : PairedEvaluationState st actual sigma names)
    (inputs : RawRecordExactEvaluationInputs env.toEvaluatorRuntime bounds actual [] 6 ceiling names
      fuel steps pending hits s caller m w dynamic)
    (enough : 6+headCost+3+(printed.length+2)≤fuel)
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
      sigma names (RepairedReader.evaluationCall 18 (mapPtr sigma clauses) (mapPtr sigma environment) caller)
      [] headRequests headCost printed byte event true 6 fuel ceiling steps s caller m w := by
  let sTick:=scanTickStore env.toScanRuntime s fuel steps
  let f:=RepairedReader.evconTestFrame env.inst (mapPtr sigma clauses) (mapPtr sigma environment)
    (mapPtr sigma oldClause) (.cell (sigma index))
  have positive : 0<fuel := by omega
  have tickState : RawRecordEvaluationState env.toEvaluatorRuntime bounds actual names (fuel-1) (steps+BitVec.ofNat 32 1)
      pending hits sTick m dynamic :=
    ⟨inputs.state.runtime.afterTick positive,inputs.state.memory,inputs.state.nameMemory,inputs.state.pages,inputs.state.records,inputs.state.fields⟩
  have childInputs:=inputs.afterSilent tickState (EvaluationEffects.refl w)
    (used:=1) (childCost:=5) (by omega) (childCaller:=f) rfl
  have ordinary:=paired_precise_ordinary_quote_print_dotted_tail_host_limit_failure env.toEvaluatorRuntime bounds b printer bindings names effects st index arguments environment quoted rest head quoteIndex valueIndex offset cellFound tailDifferent ceiling node different found quote selected oldEnvironment oldValue allocationBound
    middle headRequests headCost headSource printed byte tailName spelling event actual sigma (fuel-1) (steps+BitVec.ofNat 32 1)
    pending hits sTick m f w dynamic paired childInputs (by omega) outputRoom eventRoom full
  obtain ⟨actual1,tau,s1,m1,w1,pending1,hits1,dynamic1,paired1,saved1,state1,heap1,atoms1,growth1,effects1,input1,
    sHead,wHead,headState,headEffects,combined,headFrame,faultState,faultFrame,failed⟩:=ordinary
  have actualClause:=paired_original_fetch paired.heap paired.included paired.atoms inputs.state clauseNode
  have actualTest:=paired_original_fetch paired.heap paired.included paired.atoms inputs.state testNode
  have entry:=RepairedReader.evcon_repair_test_call_prefix env.toEvconRepairRuntime actual fuel names.finish steps
    (BitVec.ofNat 32 actual.cache.toNat) pending (BitVec.ofNat 32 bounds.scratch) s m caller
    (mapPtr sigma clauses) (mapPtr sigma environment) (mapPtr sigma oldClause) (mapPtr sigma oldTail)
    (.cell (sigma index)) (mapPtr sigma payload) inputs.state.runtime.toReadRuntimeState
    inputs.state.memory positive inputs.instanceEq actualClause actualTest
  obtain ⟨_,entryRun,_⟩:=browser_run_of_reduceTrans entry b w
  have wrapped:=(((failed.append (toEList RepairedReader.evconAfterTest)).label 1 []).native caller 1).before entryRun
  have fuelEq : fuel-1-5=fuel-6 := by omega
  have stepsEq : steps+BitVec.ofNat 32 1+BitVec.ofNat 32 5=steps+BitVec.ofNat 32 6 := by
    rw [BitVec.add_assoc,←BitVec.ofNat_add]
  rw [fuelEq,stepsEq] at state1 headState faultState faultFrame wrapped
  exact ⟨actual1,tau,s1,m1,w1,pending1,hits1,dynamic1,paired1,saved1,state1,heap1,atoms1,growth1,effects1,input1,
    sHead,wHead,headState,headEffects,combined,headFrame,faultState,faultFrame,wrapped⟩

/-- Actual guardless Evcon18 tick/current ORIGINAL clause/test fetches construct
its ordinary Eval22 predicate, genuine QUOTE/NIL/alloc12 and full PRINT successful
head then cons tail host fault. No child/head IH or future target source/run/failure;
all THREE raw states/maps/counters/I/O and pending refetch/select/branches survive. -/
theorem paired_precise_evcon_predicate_quote_print_cons_tail_host_limit_failure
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
    (actual : AssemblyLisp.EvalState) (sigma : Nat → Nat) (fuel : Nat) (steps pending hits : I32)
    (s : StoreRecord) (m : Memory) (caller : Frame) (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (paired : PairedEvaluationState st actual sigma names)
    (inputs : RawRecordExactEvaluationInputs env.toEvaluatorRuntime bounds actual [] 6 ceiling names
      fuel steps pending hits s caller m w dynamic)
    (enough : 6+headCost+3+(printed.length+3)≤fuel)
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
      sigma names (RepairedReader.evaluationCall 18 (mapPtr sigma clauses) (mapPtr sigma environment) caller)
      [] headRequests headCost printed byte event false 6 fuel ceiling steps s caller m w := by
  let sTick:=scanTickStore env.toScanRuntime s fuel steps
  let f:=RepairedReader.evconTestFrame env.inst (mapPtr sigma clauses) (mapPtr sigma environment)
    (mapPtr sigma oldClause) (.cell (sigma index))
  have positive : 0<fuel := by omega
  have tickState : RawRecordEvaluationState env.toEvaluatorRuntime bounds actual names (fuel-1) (steps+BitVec.ofNat 32 1)
      pending hits sTick m dynamic :=
    ⟨inputs.state.runtime.afterTick positive,inputs.state.memory,inputs.state.nameMemory,inputs.state.pages,inputs.state.records,inputs.state.fields⟩
  have childInputs:=inputs.afterSilent tickState (EvaluationEffects.refl w)
    (used:=1) (childCost:=5) (by omega) (childCaller:=f) rfl
  have ordinary:=paired_precise_ordinary_quote_print_cons_tail_host_limit_failure env.toEvaluatorRuntime bounds b printer bindings names effects st index arguments environment quoted rest head quoteIndex valueIndex tailIndex offset cellTail cellFound tailFound ceiling node different found quote selected oldEnvironment oldValue allocationBound
    middle headRequests headCost headSource printed byte tailName spelling event actual sigma (fuel-1) (steps+BitVec.ofNat 32 1)
    pending hits sTick m f w dynamic paired childInputs (by omega) outputRoom eventRoom full
  obtain ⟨actual1,tau,s1,m1,w1,pending1,hits1,dynamic1,paired1,saved1,state1,heap1,atoms1,growth1,effects1,input1,
    sHead,wHead,headState,headEffects,combined,headFrame,faultState,faultFrame,failed⟩:=ordinary
  have actualClause:=paired_original_fetch paired.heap paired.included paired.atoms inputs.state clauseNode
  have actualTest:=paired_original_fetch paired.heap paired.included paired.atoms inputs.state testNode
  have entry:=RepairedReader.evcon_repair_test_call_prefix env.toEvconRepairRuntime actual fuel names.finish steps
    (BitVec.ofNat 32 actual.cache.toNat) pending (BitVec.ofNat 32 bounds.scratch) s m caller
    (mapPtr sigma clauses) (mapPtr sigma environment) (mapPtr sigma oldClause) (mapPtr sigma oldTail)
    (.cell (sigma index)) (mapPtr sigma payload) inputs.state.runtime.toReadRuntimeState
    inputs.state.memory positive inputs.instanceEq actualClause actualTest
  obtain ⟨_,entryRun,_⟩:=browser_run_of_reduceTrans entry b w
  have wrapped:=(((failed.append (toEList RepairedReader.evconAfterTest)).label 1 []).native caller 1).before entryRun
  have fuelEq : fuel-1-5=fuel-6 := by omega
  have stepsEq : steps+BitVec.ofNat 32 1+BitVec.ofNat 32 5=steps+BitVec.ofNat 32 6 := by
    rw [BitVec.add_assoc,←BitVec.ofNat_add]
  rw [fuelEq,stepsEq] at state1 headState faultState faultFrame wrapped
  exact ⟨actual1,tau,s1,m1,w1,pending1,hits1,dynamic1,paired1,saved1,state1,heap1,atoms1,growth1,effects1,input1,
    sHead,wHead,headState,headEffects,combined,headFrame,faultState,faultFrame,wrapped⟩

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evcon_predicate_quote_print_dotted_tail_host_limit_failure
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evcon_predicate_quote_print_cons_tail_host_limit_failure
