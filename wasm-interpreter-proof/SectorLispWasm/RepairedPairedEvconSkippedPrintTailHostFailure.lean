import SectorLispWasm.RepairedPairedEvconPredicatePrintTailHostFailure
import SectorLispWasm.RepairedPairedPreciseEvconCases

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm
set_option maxHeartbeats 4000000

/-- Actual Evcon18 completes ANY precise NIL predicate trace, re-fetches the
CURRENT original tail, executes hit8 and recursive18, then constructs genuine
QUOTE/NIL/alloc12/PRINT head and dotted atomic-tail host fault. Only the successful
predicate IH is explicit; no failed tail/head IH or future target run/state. All
THREE raw PRINT states, saved maps, ordered I/O and suspended returns survive. -/
theorem paired_precise_evcon_skipped_quote_print_dotted_tail_host_limit_failure
    (env : RepairedReader.CurrentEvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (printer : ListRuntime) (bindings : RepairedReader.EvaluatorPrintBindings env.toEvaluatorRuntime printer)
    (before names : SourceNames) (effects : AssemblyLisp.PrimitiveEffects) (st mid : AssemblyLisp.EvalState)
    (index : Nat) (arguments environment quoted rest head : Ptr) (quoteIndex valueIndex offset : Nat)
    (cellFound : mid.data.heap valueIndex=some (head,.atom offset)) (tailDifferent : offset≠0) (ceiling : EvaluationCeiling)
    (node : AssemblyLisp.fetch mid (.cell index)=some (.atom 28,arguments))
    (different : arguments≠.atom 0)
    (found : AssemblyLisp.fetch mid arguments=some (.cell quoteIndex,.atom 0))
    (quote : AssemblyLisp.fetch mid (.cell quoteIndex)=some (.atom 12,quoted))
    (selected : AssemblyLisp.fetch mid quoted=some (.cell valueIndex,rest))
    (oldEnvironment : OldPtr st.data.next environment) (oldValue : OldPtr mid.data.next (.cell valueIndex)) (allocationBound : mid.data.next+1≤ceiling.heap)
    (printMiddle : AssemblyPrinter.PrintRegisters) (headRequests : List X86.TeletypeRequest) (headCost : Nat)
    (headSource : PrintObjectCost browserPrintContext (AssemblyLisp.alloc mid (.cell valueIndex) (.atom 0)) names.spelling head
      (AssemblyPrinter.putCharacter ⟨28,X86.encodePtr environment⟩ 40) printMiddle headRequests headCost)
    (printed : List X86.Byte) (byte : X86.Byte) (tailName : List X86.Byte)
    (spelling : names.spelling offset=some (printed++byte::tailName)) (event : Bool)
    (clauses oldClause oldTail test payload clause tail nextClause nextTail nextPayload : Ptr)
    (first : List X86.BiosEvent) (predicateCost : Nat)
    (clauseNode : AssemblyLisp.fetch st clauses=some (oldClause,oldTail))
    (testNode : AssemblyLisp.fetch st oldClause=some (test,payload))
    (oldClauses : OldPtr st.data.next clauses) (frontier : st.data.next≤mid.data.next)
    (predicateSource : SourceTraceEffects st mid first)
    (current : AssemblyLisp.fetch mid clauses=some (clause,tail))
    (nextNode : AssemblyLisp.fetch mid tail=some (nextClause,nextTail))
    (nextTestNode : AssemblyLisp.fetch mid nextClause=some (.cell index,nextPayload))
    (predicateIH : PairedPreciseEvaluationSimulation env.toEvaluatorRuntime bounds b st mid before names (.atom 0) first predicateCost ceiling
      (fun sigma => RepairedReader.evaluationCall 22 (mapPtr sigma test) (mapPtr sigma environment)))
    (actual : AssemblyLisp.EvalState) (sigma : Nat → Nat) (fuel : Nat) (steps pending hits : I32)
    (s : StoreRecord) (m : Memory) (caller : Frame) (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (paired : PairedEvaluationState st actual sigma before)
    (inputs : RawRecordExactEvaluationInputs env.toEvaluatorRuntime bounds actual first (1+predicateCost+6) ceiling before
      fuel steps pending hits s caller m w dynamic)
    (enough : 1+predicateCost+6+headCost+3+(printed.length+2)≤fuel)
    (outputRoom : w.output.length+(first.filterMap biosOutput).length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+headRequests.length+1+
      (AssemblyPrinter.nameRequests browserPrintContext printed).length+
      (if event then 1 else 0)≤262144)
    (eventRoom : w.events.length+first.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+headRequests.length+1+
      (AssemblyPrinter.nameRequests browserPrintContext printed).length≤524288)
    (full : if event then 524288≤w.events.length+first.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+
        headRequests.length+1+(AssemblyPrinter.nameRequests browserPrintContext printed).length
      else 262144≤w.output.length+(first.filterMap biosOutput).length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+
        headRequests.length+1+(AssemblyPrinter.nameRequests browserPrintContext printed).length) :
    PairedEnclosingPrintTailHostFaultResult env.toEvaluatorRuntime bounds b printer st (AssemblyLisp.alloc mid (.cell valueIndex) (.atom 0))
      sigma names (RepairedReader.evaluationCall 18 (mapPtr sigma clauses) (mapPtr sigma environment) caller)
      first headRequests headCost printed byte event true (1+predicateCost+6) fuel ceiling steps s caller m w := by
  obtain ⟨actualMid,tau,pairedMid,savedMap,_,sMid,mMid,wMid,pendingMid,hitsMid,dynamicMid,prefixRun,
      prefixState,laterInputs,_,prefixGrowth,prefixEffects⟩:=
    paired_precise_evaluation_evcon_predicate env bounds b before names st mid actual sigma clauses environment
      oldClause oldTail test payload (.atom 0) clause tail first [] predicateCost 6 ceiling
      clauseNode testNode oldClauses predicateSource current predicateIH fuel steps pending hits s m caller w dynamic paired
      (by simpa only [List.append_nil] using inputs)
  let f:=RepairedReader.evconRefetchFrame env.inst (mapPtr sigma clauses) (mapPtr sigma environment)
    (mapPtr tau clause) (mapPtr sigma test) (.atom 0) (mapPtr tau tail)
  obtain ⟨_,skipPrefix⟩:=RepairedReader.evcon_skipped_call_prefix env.toEvaluatorRuntime sMid caller b wMid
    (mapPtr sigma clauses) (mapPtr sigma environment) (mapPtr tau clause) (mapPtr sigma test)
    (mapPtr tau tail) laterInputs.state.runtime.funcs
  have childOldEnvironment : OldPtr mid.data.next environment := by
    cases environment <;> simp_all only [OldPtr] <;> omega
  have output : wMid.output.length=w.output.length+(first.filterMap biosOutput).length := by
    rw [prefixEffects.output,List.length_append]
  have events : wMid.events.length=w.events.length+first.length := by
    rw [prefixEffects.events,List.length_append,List.length_map]
  have recursive:=paired_precise_evcon_predicate_quote_print_dotted_tail_host_limit_failure env bounds b printer bindings names effects mid index arguments environment quoted rest head quoteIndex valueIndex offset cellFound tailDifferent ceiling node different found quote selected childOldEnvironment oldValue allocationBound
    printMiddle headRequests headCost headSource printed byte tailName spelling event tail nextClause nextTail nextPayload nextNode nextTestNode
    actualMid tau (fuel-(1+predicateCost)) (steps+BitVec.ofNat 32 (1+predicateCost))
    pendingMid hitsMid sMid mMid f (hitWorld wMid 8) dynamicMid pairedMid (laterInputs.afterHit 8) (by omega)
    (by simpa only [hitWorld,output] using outputRoom) (by simpa only [hitWorld,events] using eventRoom)
    (by cases event <;> simp only [Bool.false_eq_true,ite_false,ite_true] at full ⊢
        · simpa only [hitWorld,output] using full
        · simpa only [hitWorld,events] using full)
  obtain ⟨actual1,rho,s1,m1,w1,pending1,hits1,dynamic1,paired1,childSaved,state1,heap1,atoms1,growth1,effects1,input1,
    sHead,wHead,headState,headEffects,combined,headFrame,faultState,faultFrame,failed⟩:=recursive
  have environmentSaved:=saved_pair_pointer savedMap oldEnvironment
  simp only [environmentSaved] at failed
  let suffix:=toEList RepairedReader.evconSelected
  have wrapped:=((((((failed.append [.basic .return_]).label 0 []).append suffix).label 1 []).native caller 1).before skipPrefix).before prefixRun
  have fuelEq : fuel-(1+predicateCost)-6=fuel-(1+predicateCost+6) := by omega
  have stepsEq : steps+BitVec.ofNat 32 (1+predicateCost)+BitVec.ofNat 32 6=
      steps+BitVec.ofNat 32 (1+predicateCost+6) := by rw [BitVec.add_assoc,←BitVec.ofNat_add]
  rw [fuelEq,stepsEq] at state1 headState faultState faultFrame wrapped
  have fullEffects:=prefixEffects.trans ((EvaluationEffects.hit wMid 8).trans effects1)
  have combinedEffects:=prefixEffects.trans ((EvaluationEffects.hit wMid 8).trans combined)
  simp only [List.nil_append,List.append_nil] at fullEffects combinedEffects
  have saved:=saved_pair_map_trans savedMap (saved_pair_map_mono frontier childSaved)
  exact ⟨actual1,rho,s1,m1,w1,pending1,hits1,dynamic1,paired1,saved,state1,heap1,atoms1,Nat.le_trans prefixGrowth growth1,fullEffects,input1,
    sHead,wHead,headState,headEffects,combinedEffects,headFrame,faultState,faultFrame,wrapped⟩

/-- Actual Evcon18 completes ANY precise NIL predicate trace, re-fetches the
CURRENT original tail, executes hit8 and recursive18, then constructs genuine
QUOTE/NIL/alloc12/PRINT head and cons atomic-tail host fault. Only the successful
predicate IH is explicit; no failed tail/head IH or future target run/state. All
THREE raw PRINT states, saved maps, ordered I/O and suspended returns survive. -/
theorem paired_precise_evcon_skipped_quote_print_cons_tail_host_limit_failure
    (env : RepairedReader.CurrentEvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (printer : ListRuntime) (bindings : RepairedReader.EvaluatorPrintBindings env.toEvaluatorRuntime printer)
    (before names : SourceNames) (effects : AssemblyLisp.PrimitiveEffects) (st mid : AssemblyLisp.EvalState)
    (index : Nat) (arguments environment quoted rest head : Ptr) (quoteIndex valueIndex tailIndex offset : Nat) (cellTail : Ptr)
    (cellFound : mid.data.heap valueIndex=some (head,.cell tailIndex))
    (tailFound : (AssemblyLisp.alloc mid (.cell valueIndex) (.atom 0)).data.heap tailIndex=some (.atom offset,cellTail)) (ceiling : EvaluationCeiling)
    (node : AssemblyLisp.fetch mid (.cell index)=some (.atom 28,arguments))
    (different : arguments≠.atom 0)
    (found : AssemblyLisp.fetch mid arguments=some (.cell quoteIndex,.atom 0))
    (quote : AssemblyLisp.fetch mid (.cell quoteIndex)=some (.atom 12,quoted))
    (selected : AssemblyLisp.fetch mid quoted=some (.cell valueIndex,rest))
    (oldEnvironment : OldPtr st.data.next environment) (oldValue : OldPtr mid.data.next (.cell valueIndex)) (allocationBound : mid.data.next+1≤ceiling.heap)
    (printMiddle : AssemblyPrinter.PrintRegisters) (headRequests : List X86.TeletypeRequest) (headCost : Nat)
    (headSource : PrintObjectCost browserPrintContext (AssemblyLisp.alloc mid (.cell valueIndex) (.atom 0)) names.spelling head
      (AssemblyPrinter.putCharacter ⟨28,X86.encodePtr environment⟩ 40) printMiddle headRequests headCost)
    (printed : List X86.Byte) (byte : X86.Byte) (tailName : List X86.Byte)
    (spelling : names.spelling offset=some (printed++byte::tailName)) (event : Bool)
    (clauses oldClause oldTail test payload clause tail nextClause nextTail nextPayload : Ptr)
    (first : List X86.BiosEvent) (predicateCost : Nat)
    (clauseNode : AssemblyLisp.fetch st clauses=some (oldClause,oldTail))
    (testNode : AssemblyLisp.fetch st oldClause=some (test,payload))
    (oldClauses : OldPtr st.data.next clauses) (frontier : st.data.next≤mid.data.next)
    (predicateSource : SourceTraceEffects st mid first)
    (current : AssemblyLisp.fetch mid clauses=some (clause,tail))
    (nextNode : AssemblyLisp.fetch mid tail=some (nextClause,nextTail))
    (nextTestNode : AssemblyLisp.fetch mid nextClause=some (.cell index,nextPayload))
    (predicateIH : PairedPreciseEvaluationSimulation env.toEvaluatorRuntime bounds b st mid before names (.atom 0) first predicateCost ceiling
      (fun sigma => RepairedReader.evaluationCall 22 (mapPtr sigma test) (mapPtr sigma environment)))
    (actual : AssemblyLisp.EvalState) (sigma : Nat → Nat) (fuel : Nat) (steps pending hits : I32)
    (s : StoreRecord) (m : Memory) (caller : Frame) (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (paired : PairedEvaluationState st actual sigma before)
    (inputs : RawRecordExactEvaluationInputs env.toEvaluatorRuntime bounds actual first (1+predicateCost+6) ceiling before
      fuel steps pending hits s caller m w dynamic)
    (enough : 1+predicateCost+6+headCost+3+(printed.length+3)≤fuel)
    (outputRoom : w.output.length+(first.filterMap biosOutput).length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+headRequests.length+1+
      (AssemblyPrinter.nameRequests browserPrintContext printed).length+
      (if event then 1 else 0)≤262144)
    (eventRoom : w.events.length+first.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+headRequests.length+1+
      (AssemblyPrinter.nameRequests browserPrintContext printed).length≤524288)
    (full : if event then 524288≤w.events.length+first.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+
        headRequests.length+1+(AssemblyPrinter.nameRequests browserPrintContext printed).length
      else 262144≤w.output.length+(first.filterMap biosOutput).length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+
        headRequests.length+1+(AssemblyPrinter.nameRequests browserPrintContext printed).length) :
    PairedEnclosingPrintTailHostFaultResult env.toEvaluatorRuntime bounds b printer st (AssemblyLisp.alloc mid (.cell valueIndex) (.atom 0))
      sigma names (RepairedReader.evaluationCall 18 (mapPtr sigma clauses) (mapPtr sigma environment) caller)
      first headRequests headCost printed byte event false (1+predicateCost+6) fuel ceiling steps s caller m w := by
  obtain ⟨actualMid,tau,pairedMid,savedMap,_,sMid,mMid,wMid,pendingMid,hitsMid,dynamicMid,prefixRun,
      prefixState,laterInputs,_,prefixGrowth,prefixEffects⟩:=
    paired_precise_evaluation_evcon_predicate env bounds b before names st mid actual sigma clauses environment
      oldClause oldTail test payload (.atom 0) clause tail first [] predicateCost 6 ceiling
      clauseNode testNode oldClauses predicateSource current predicateIH fuel steps pending hits s m caller w dynamic paired
      (by simpa only [List.append_nil] using inputs)
  let f:=RepairedReader.evconRefetchFrame env.inst (mapPtr sigma clauses) (mapPtr sigma environment)
    (mapPtr tau clause) (mapPtr sigma test) (.atom 0) (mapPtr tau tail)
  obtain ⟨_,skipPrefix⟩:=RepairedReader.evcon_skipped_call_prefix env.toEvaluatorRuntime sMid caller b wMid
    (mapPtr sigma clauses) (mapPtr sigma environment) (mapPtr tau clause) (mapPtr sigma test)
    (mapPtr tau tail) laterInputs.state.runtime.funcs
  have childOldEnvironment : OldPtr mid.data.next environment := by
    cases environment <;> simp_all only [OldPtr] <;> omega
  have output : wMid.output.length=w.output.length+(first.filterMap biosOutput).length := by
    rw [prefixEffects.output,List.length_append]
  have events : wMid.events.length=w.events.length+first.length := by
    rw [prefixEffects.events,List.length_append,List.length_map]
  have recursive:=paired_precise_evcon_predicate_quote_print_cons_tail_host_limit_failure env bounds b printer bindings names effects mid index arguments environment quoted rest head quoteIndex valueIndex tailIndex offset cellTail cellFound tailFound ceiling node different found quote selected childOldEnvironment oldValue allocationBound
    printMiddle headRequests headCost headSource printed byte tailName spelling event tail nextClause nextTail nextPayload nextNode nextTestNode
    actualMid tau (fuel-(1+predicateCost)) (steps+BitVec.ofNat 32 (1+predicateCost))
    pendingMid hitsMid sMid mMid f (hitWorld wMid 8) dynamicMid pairedMid (laterInputs.afterHit 8) (by omega)
    (by simpa only [hitWorld,output] using outputRoom) (by simpa only [hitWorld,events] using eventRoom)
    (by cases event <;> simp only [Bool.false_eq_true,ite_false,ite_true] at full ⊢
        · simpa only [hitWorld,output] using full
        · simpa only [hitWorld,events] using full)
  obtain ⟨actual1,rho,s1,m1,w1,pending1,hits1,dynamic1,paired1,childSaved,state1,heap1,atoms1,growth1,effects1,input1,
    sHead,wHead,headState,headEffects,combined,headFrame,faultState,faultFrame,failed⟩:=recursive
  have environmentSaved:=saved_pair_pointer savedMap oldEnvironment
  simp only [environmentSaved] at failed
  let suffix:=toEList RepairedReader.evconSelected
  have wrapped:=((((((failed.append [.basic .return_]).label 0 []).append suffix).label 1 []).native caller 1).before skipPrefix).before prefixRun
  have fuelEq : fuel-(1+predicateCost)-6=fuel-(1+predicateCost+6) := by omega
  have stepsEq : steps+BitVec.ofNat 32 (1+predicateCost)+BitVec.ofNat 32 6=
      steps+BitVec.ofNat 32 (1+predicateCost+6) := by rw [BitVec.add_assoc,←BitVec.ofNat_add]
  rw [fuelEq,stepsEq] at state1 headState faultState faultFrame wrapped
  have fullEffects:=prefixEffects.trans ((EvaluationEffects.hit wMid 8).trans effects1)
  have combinedEffects:=prefixEffects.trans ((EvaluationEffects.hit wMid 8).trans combined)
  simp only [List.nil_append,List.append_nil] at fullEffects combinedEffects
  have saved:=saved_pair_map_trans savedMap (saved_pair_map_mono frontier childSaved)
  exact ⟨actual1,rho,s1,m1,w1,pending1,hits1,dynamic1,paired1,saved,state1,heap1,atoms1,Nat.le_trans prefixGrowth growth1,fullEffects,input1,
    sHead,wHead,headState,headEffects,combinedEffects,headFrame,faultState,faultFrame,wrapped⟩

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evcon_skipped_quote_print_dotted_tail_host_limit_failure
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evcon_skipped_quote_print_cons_tail_host_limit_failure
