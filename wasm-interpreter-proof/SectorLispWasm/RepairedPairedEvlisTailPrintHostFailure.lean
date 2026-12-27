import SectorLispWasm.RepairedPairedEvlisPrintTailHostFailure
import SectorLispWasm.RepairedPairedPreciseEvlis

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm
set_option maxHeartbeats 4000000

/-- The completed outer Eval head and all THREE subsequent PRINT raw states.
Both saved-map stages, intermediate memory growth/ordered I/O/remaining input
remain coupled to the actual child prefix; no future target execution is an input. -/
def PairedEvlisTailPrintHostFaultResult (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (printer : ListRuntime) (source mid out : AssemblyLisp.EvalState) (sigma : Nat → Nat) (names : SourceNames)
    (parentArguments environment headValue : Ptr) (firstEvents : List X86.BiosEvent) (evalHeadCost : Nat)
    (headRequests : List X86.TeletypeRequest) (headCost : Nat) (printed : List X86.Byte) (byte : X86.Byte)
    (event dotted : Bool) (fuel : Nat) (ceiling : EvaluationCeiling) (steps : I32)
    (s : StoreRecord) (caller : Frame) (m : Memory) (w : HostWorld) : Prop :=
  ∃ actualPrefix tauPrefix sPrefix mPrefix wPrefix pendingPrefix hitsPrefix dynamicPrefix,
    PairedEvaluationState mid actualPrefix tauPrefix names ∧ SavedPairMap source.data.next sigma tauPrefix ∧
    RawRecordEvaluationState env bounds actualPrefix names (fuel-(1+evalHeadCost))
      (steps+BitVec.ofNat 32 (1+evalHeadCost)) pendingPrefix hitsPrefix sPrefix mPrefix dynamicPrefix ∧
    actualPrefix.data.next≤ceiling.heap ∧ names.finish≤ceiling.atoms ∧ Encodable (mapPtr tauPrefix headValue) ∧
    lengthMem m≤lengthMem mPrefix ∧ EvaluationEffects w wPrefix firstEvents ∧ ScanInput wPrefix mid.world.keys ∧
  ∃ actual tau s1 m1 w1 pending1 hits1 dynamic1,
    PairedEvaluationState out actual tau names ∧ SavedPairMap source.data.next sigma tau ∧ SavedPairMap mid.data.next tauPrefix tau ∧
    lengthMem mPrefix≤lengthMem m1 ∧ EvaluationEffects wPrefix w1 [] ∧
    RawRecordEvaluationState env bounds actual names (fuel-(1+evalHeadCost+6)) (steps+BitVec.ofNat 32 (1+evalHeadCost+6))
      pending1 hits1 s1 m1 dynamic1 ∧ actual.data.next≤ceiling.heap ∧ names.finish≤ceiling.atoms ∧
    lengthMem m≤lengthMem m1 ∧ EvaluationEffects w w1 firstEvents ∧ ScanInput w1 out.world.keys ∧
    ∃ sHead wHead,
      RawRecordEvaluationState env bounds actual names (fuel-(1+evalHeadCost+6)-(headCost+3))
        (steps+BitVec.ofNat 32 (1+evalHeadCost+6)+BitVec.ofNat 32 (headCost+3)) pending1 hits1 sHead m1 dynamic1 ∧
      PrintEffects w1 wHead (AssemblyPrinter.characterRequests browserPrintContext 40++headRequests) ∧
      EvaluationEffects w wHead (firstEvents++(AssemblyPrinter.characterRequests browserPrintContext 40++headRequests).map X86.BiosEvent.teletype) ∧
      PrintStoreFrame s1 sHead ∧
      let fault:=nameHostFault event
        (printPrefixStore printer.toPrintRuntime sHead (fuel-(1+evalHeadCost+6)-(headCost+3))
          (steps+BitVec.ofNat 32 (1+evalHeadCost+6)+BitVec.ofNat 32 (headCost+3)) (printed.length+(if dotted then 2 else 3)))
        (nameWorld (hitWorld (characterWorld (hitWorld wHead (if dotted then 37 else 36))
          (extendedByte (if dotted then 249 else 32))) 34) printed) byte
      RawRecordEvaluationState env bounds actual names (fuel-(1+evalHeadCost+6)-(headCost+3)-(printed.length+(if dotted then 2 else 3)))
        (steps+BitVec.ofNat 32 (1+evalHeadCost+6)+BitVec.ofNat 32 (headCost+3)+BitVec.ofNat 32 (printed.length+(if dotted then 2 else 3)))
        pending1 hits1 fault.store m1 dynamic1 ∧
      PrintStoreFrame s1 fault.store ∧
      BrowserFailedExecution b ⟨s,caller,RepairedReader.evaluationCall 17 (mapPtr sigma parentArguments) (mapPtr sigma environment) caller,w⟩ fault


/-- Evlis17 constructs a SAME precise successful outer Eval22 head with ANY
ordered READ/PRINT events/current original heap-map, prepares the saved tail and
constructs its genuine original QUOTE/PRINT successful head then dotted atomic-tail
host fault. One explicit successful Eval head IH; no failed-tail/PRINT head IH or
future target source/run/failure/successor state. All FOUR raw stores, both map
stages, earlier I/O, consumed input and pending outer allocation/tails survive. -/
theorem paired_precise_evlis_completed_head_print_dotted_tail_host_limit_failure
    (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (printer : ListRuntime) (bindings : RepairedReader.EvaluatorPrintBindings env printer)
    (before names : SourceNames) (effects : AssemblyLisp.PrimitiveEffects) (st mid : AssemblyLisp.EvalState)
    (index : Nat) (arguments environment quoted rest head : Ptr) (quoteIndex valueIndex offset : Nat)
    (cellFound : mid.data.heap valueIndex=some (head,.atom offset)) (tailDifferent : offset≠0) (ceiling : EvaluationCeiling)
    (node : AssemblyLisp.fetch mid (.cell index)=some (.atom 28,arguments))
    (different : arguments≠.atom 0)
    (found : AssemblyLisp.fetch mid arguments=some (.cell quoteIndex,.atom 0))
    (quote : AssemblyLisp.fetch mid (.cell quoteIndex)=some (.atom 12,quoted))
    (selected : AssemblyLisp.fetch mid quoted=some (.cell valueIndex,rest))
    (oldEnvironment : OldPtr st.data.next environment) (oldValue : OldPtr mid.data.next (.cell valueIndex)) (allocationBound : mid.data.next+1≤ceiling.heap)
    (middle : AssemblyPrinter.PrintRegisters) (headRequests : List X86.TeletypeRequest) (headCost : Nat)
    (headSource : PrintObjectCost browserPrintContext (AssemblyLisp.alloc mid (.cell valueIndex) (.atom 0)) names.spelling head
      (AssemblyPrinter.putCharacter ⟨28,X86.encodePtr environment⟩ 40) middle headRequests headCost)
    (printed : List X86.Byte) (byte : X86.Byte) (tailName : List X86.Byte)
    (spelling : names.spelling offset=some (printed++byte::tailName)) (event : Bool)
    (outerArguments savedTail : Ptr) (outerDifferent : outerArguments≠.atom 0)
    (outerFound : AssemblyLisp.fetch mid outerArguments=some (.cell index,savedTail))
    (parentArguments expression headValue : Ptr) (headEvents : List X86.BiosEvent) (evalHeadCost : Nat)
    (parentDifferent : parentArguments≠.atom 0)
    (parentFound : AssemblyLisp.fetch st parentArguments=some (expression,outerArguments))
    (oldTail : OldPtr st.data.next outerArguments) (frontier : st.data.next≤mid.data.next)
    (headTrace : SourceTraceEffects st mid headEvents)
    (headIH : PairedPreciseEvaluationSimulation env bounds b st mid before names headValue headEvents evalHeadCost ceiling
      (fun sigma => RepairedReader.evaluationCall 22 (mapPtr sigma expression) (mapPtr sigma environment)))
    (actual : AssemblyLisp.EvalState) (sigma : Nat → Nat) (fuel : Nat) (steps pending hits : I32)
    (s : StoreRecord) (m : Memory) (caller : Frame) (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (paired : PairedEvaluationState st actual sigma before)
    (inputs : RawRecordExactEvaluationInputs env bounds actual headEvents (1+evalHeadCost+6) ceiling before
      fuel steps pending hits s caller m w dynamic)
    (enough : 1+evalHeadCost+6+headCost+3+(printed.length+2)≤fuel)
    (outputRoom : w.output.length+(headEvents.filterMap biosOutput).length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+headRequests.length+1+
      (AssemblyPrinter.nameRequests browserPrintContext printed).length+
      (if event then 1 else 0)≤262144)
    (eventRoom : w.events.length+headEvents.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+headRequests.length+1+
      (AssemblyPrinter.nameRequests browserPrintContext printed).length≤524288)
    (full : if event then 524288≤w.events.length+headEvents.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+
        headRequests.length+1+(AssemblyPrinter.nameRequests browserPrintContext printed).length
      else 262144≤w.output.length+(headEvents.filterMap biosOutput).length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+
        headRequests.length+1+(AssemblyPrinter.nameRequests browserPrintContext printed).length) :
    PairedEvlisTailPrintHostFaultResult env bounds b printer st mid (AssemblyLisp.alloc mid (.cell valueIndex) (.atom 0))
      sigma names parentArguments environment headValue headEvents evalHeadCost headRequests headCost printed byte event
      true fuel ceiling steps s caller m w := by
  let sTick:=scanTickStore env.toScanRuntime s fuel steps
  let f:=evlisSavedFrame env.inst (mapPtr sigma parentArguments) (mapPtr sigma environment)
    (mapPtr sigma expression) (mapPtr sigma outerArguments)
  have positive : 0<fuel := by omega
  have tickState : RawRecordEvaluationState env bounds actual before (fuel-1) (steps+BitVec.ofNat 32 1)
      pending hits sTick m dynamic :=
    ⟨inputs.state.runtime.afterTick positive,inputs.state.memory,inputs.state.nameMemory,inputs.state.pages,inputs.state.records,inputs.state.fields⟩
  have headBase : RawRecordExactEvaluationInputs env bounds actual headEvents (1+evalHeadCost) ceiling before
      fuel steps pending hits s caller m w dynamic :=
    (show RawRecordExactEvaluationInputs env bounds actual (headEvents++[]) (1+evalHeadCost+6) ceiling before
      fuel steps pending hits s caller m w dynamic from by simpa only [List.append_nil] using inputs).tracePrefix (by omega)
  have headInputs:=headBase.afterSilent tickState (EvaluationEffects.hit w 6)
    (used:=1) (childCost:=evalHeadCost) (by omega) (childCaller:=f) rfl
  obtain ⟨actualPrefix,tauPrefix,pairedPrefix,savedPrefix,_,sPrefix,mPrefix,wPrefix,pendingPrefix,hitsPrefix,dynamicPrefix,
      headRun,prefixState,prefixHeap,prefixAtoms,prefixEncoded,prefixGrowth,prefixEffects,prefixInput⟩:=
    headIH actual sigma (fuel-1) (steps+BitVec.ofNat 32 1) pending hits sTick m f (hitWorld w 6) dynamic paired headInputs
  have fuelHead : fuel-1-evalHeadCost=fuel-(1+evalHeadCost) := by omega
  have stepsHead : steps+BitVec.ofNat 32 1+BitVec.ofNat 32 evalHeadCost=steps+BitVec.ofNat 32 (1+evalHeadCost) := by
    rw [BitVec.add_assoc,←BitVec.ofNat_add]
  rw [fuelHead,stepsHead] at prefixState
  let f4:=setLocalFrame f 4 (.int32 (runtimeWord (mapPtr tauPrefix headValue)))
  have headActual : EvaluationEffects w wPrefix headEvents := by
    simpa only [List.nil_append] using (EvaluationEffects.hit w 6).trans prefixEffects
  have tailInputs:=
    (show RawRecordExactEvaluationInputs env bounds actual (headEvents++[]) (1+evalHeadCost+6) ceiling before
      fuel steps pending hits s caller m w dynamic from by simpa only [List.append_nil] using inputs).afterPrefix
    (paired.trace pairedPrefix headTrace) headActual prefixState prefixHeap prefixAtoms prefixGrowth
    (used:=1+evalHeadCost) (childCost:=6) (by omega) (childCaller:=f4) rfl
  have childOldEnvironment : OldPtr mid.data.next environment := by cases environment <;> simp_all only [OldPtr] <;> omega
  have output : wPrefix.output.length=w.output.length+(headEvents.filterMap biosOutput).length := by
    rw [headActual.output,List.length_append]
  have events : wPrefix.events.length=w.events.length+headEvents.length := by
    rw [headActual.events,List.length_append,List.length_map]
  have tailFailure:=paired_precise_evlis_quote_print_dotted_tail_host_limit_failure env bounds b printer bindings names effects mid index arguments environment quoted rest head quoteIndex valueIndex offset cellFound tailDifferent ceiling node different found quote selected childOldEnvironment oldValue allocationBound
    middle headRequests headCost headSource printed byte tailName spelling event outerArguments savedTail outerDifferent outerFound
    actualPrefix tauPrefix (fuel-(1+evalHeadCost)) (steps+BitVec.ofNat 32 (1+evalHeadCost)) pendingPrefix hitsPrefix
    sPrefix mPrefix f4 wPrefix dynamicPrefix pairedPrefix tailInputs (by omega)
    (by simpa only [output] using outputRoom) (by simpa only [events] using eventRoom)
    (by cases event <;> simp only [Bool.false_eq_true,ite_false,ite_true] at full ⊢
        · simpa only [output] using full
        · simpa only [events] using full)
  obtain ⟨actual1,rho,s1,m1,w1,pending1,hits1,dynamic1,paired1,childSaved,state1,heap1,atoms1,growth1,effects1,input1,
    sHead,wHead,headState,headEffects,combined,headFrame,faultState,faultFrame,failed⟩:=tailFailure
  have tailSaved:=saved_pair_pointer savedPrefix oldTail
  have environmentSaved:=saved_pair_pointer savedPrefix oldEnvironment
  simp only [tailSaved,environmentSaved] at failed
  let suffix:=toEList (evlisAfterHead.drop 4)
  have code : evlisAfterHead=evlisAfterHead.take 4++evlisAfterHead.drop 4 := rfl
  have prepared:=evlis_saved_tail_arguments sPrefix env.inst (mapPtr sigma parentArguments) (mapPtr sigma environment)
    (mapPtr sigma expression) (mapPtr sigma outerArguments) (mapPtr tauPrefix headValue)
  have preparedRest : ReduceTrans (sPrefix,f,[const32 (runtimeWord (mapPtr tauPrefix headValue))]++toEList evlisAfterHead)
      (sPrefix,f4,[const32 (runtimeWord (mapPtr sigma outerArguments)),const32 (runtimeWord (mapPtr sigma environment)),
        .basic (.call 17)]++suffix) := by
    rw [code]
    simpa only [ReduceTrans,ReduceTuple,toEList,List.map_append,List.append_assoc,f,f4,suffix] using reduceTrans_append prepared suffix
  obtain ⟨_,prepareRun,_⟩:=browser_run_of_reduceTrans preparedRest b wPrefix
  have firstBody:=browser_run_trans (browser_run_append headRun (toEList evlisAfterHead)) prepareRun
  have actualFound:=paired_original_fetch paired.heap paired.included paired.atoms inputs.state parentFound
  have actualDifferent : mapPtr sigma parentArguments≠.atom 0 := by
    cases parentArguments with
    | atom value => simpa only [mapPtr,Ptr.atom.injEq] using parentDifferent
    | cell address => intro impossible;cases impossible
  obtain ⟨_,entryRun⟩:=RepairedReader.evlis_head_call_prefix env actual fuel before.finish steps
    (BitVec.ofNat 32 actual.cache.toNat) pending (BitVec.ofNat 32 bounds.scratch) hits s m caller b w
    (mapPtr sigma parentArguments) (mapPtr sigma environment) (mapPtr sigma expression) (mapPtr sigma outerArguments)
    inputs.state.runtime inputs.state.memory positive inputs.instanceEq actualDifferent actualFound
  have wrapped:=((((failed.append suffix).before firstBody).label 1 []).native caller 1).before entryRun
  have fuelEq : fuel-(1+evalHeadCost)-6=fuel-(1+evalHeadCost+6) := by omega
  have stepsEq : steps+BitVec.ofNat 32 (1+evalHeadCost)+BitVec.ofNat 32 6=steps+BitVec.ofNat 32 (1+evalHeadCost+6) := by
    rw [BitVec.add_assoc,←BitVec.ofNat_add]
  rw [fuelEq,stepsEq] at state1 headState faultState faultFrame wrapped
  have fullEffects:=headActual.trans effects1
  have combinedEffects:=headActual.trans combined
  simp only [List.append_nil] at fullEffects combinedEffects
  have saved:=saved_pair_map_trans savedPrefix (saved_pair_map_mono frontier childSaved)
  refine ⟨actualPrefix,tauPrefix,sPrefix,mPrefix,wPrefix,pendingPrefix,hitsPrefix,dynamicPrefix,pairedPrefix,savedPrefix,prefixState,
    prefixHeap,prefixAtoms,prefixEncoded,prefixGrowth,headActual,?_,actual1,rho,s1,m1,w1,pending1,hits1,dynamic1,
    paired1,saved,childSaved,growth1,effects1,state1,heap1,atoms1,Nat.le_trans prefixGrowth growth1,fullEffects,input1,
    sHead,wHead,headState,headEffects,combinedEffects,headFrame,faultState,faultFrame,wrapped⟩
  rw [pairedPrefix.world];exact prefixInput

/-- Evlis17 constructs a SAME precise successful outer Eval22 head with ANY
ordered READ/PRINT events/current original heap-map, prepares the saved tail and
constructs its genuine original QUOTE/PRINT successful head then cons atomic-tail
host fault. One explicit successful Eval head IH; no failed-tail/PRINT head IH or
future target source/run/failure/successor state. All FOUR raw stores, both map
stages, earlier I/O, consumed input and pending outer allocation/tails survive. -/
theorem paired_precise_evlis_completed_head_print_cons_tail_host_limit_failure
    (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (printer : ListRuntime) (bindings : RepairedReader.EvaluatorPrintBindings env printer)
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
    (middle : AssemblyPrinter.PrintRegisters) (headRequests : List X86.TeletypeRequest) (headCost : Nat)
    (headSource : PrintObjectCost browserPrintContext (AssemblyLisp.alloc mid (.cell valueIndex) (.atom 0)) names.spelling head
      (AssemblyPrinter.putCharacter ⟨28,X86.encodePtr environment⟩ 40) middle headRequests headCost)
    (printed : List X86.Byte) (byte : X86.Byte) (tailName : List X86.Byte)
    (spelling : names.spelling offset=some (printed++byte::tailName)) (event : Bool)
    (outerArguments savedTail : Ptr) (outerDifferent : outerArguments≠.atom 0)
    (outerFound : AssemblyLisp.fetch mid outerArguments=some (.cell index,savedTail))
    (parentArguments expression headValue : Ptr) (headEvents : List X86.BiosEvent) (evalHeadCost : Nat)
    (parentDifferent : parentArguments≠.atom 0)
    (parentFound : AssemblyLisp.fetch st parentArguments=some (expression,outerArguments))
    (oldTail : OldPtr st.data.next outerArguments) (frontier : st.data.next≤mid.data.next)
    (headTrace : SourceTraceEffects st mid headEvents)
    (headIH : PairedPreciseEvaluationSimulation env bounds b st mid before names headValue headEvents evalHeadCost ceiling
      (fun sigma => RepairedReader.evaluationCall 22 (mapPtr sigma expression) (mapPtr sigma environment)))
    (actual : AssemblyLisp.EvalState) (sigma : Nat → Nat) (fuel : Nat) (steps pending hits : I32)
    (s : StoreRecord) (m : Memory) (caller : Frame) (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (paired : PairedEvaluationState st actual sigma before)
    (inputs : RawRecordExactEvaluationInputs env bounds actual headEvents (1+evalHeadCost+6) ceiling before
      fuel steps pending hits s caller m w dynamic)
    (enough : 1+evalHeadCost+6+headCost+3+(printed.length+3)≤fuel)
    (outputRoom : w.output.length+(headEvents.filterMap biosOutput).length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+headRequests.length+1+
      (AssemblyPrinter.nameRequests browserPrintContext printed).length+
      (if event then 1 else 0)≤262144)
    (eventRoom : w.events.length+headEvents.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+headRequests.length+1+
      (AssemblyPrinter.nameRequests browserPrintContext printed).length≤524288)
    (full : if event then 524288≤w.events.length+headEvents.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+
        headRequests.length+1+(AssemblyPrinter.nameRequests browserPrintContext printed).length
      else 262144≤w.output.length+(headEvents.filterMap biosOutput).length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+
        headRequests.length+1+(AssemblyPrinter.nameRequests browserPrintContext printed).length) :
    PairedEvlisTailPrintHostFaultResult env bounds b printer st mid (AssemblyLisp.alloc mid (.cell valueIndex) (.atom 0))
      sigma names parentArguments environment headValue headEvents evalHeadCost headRequests headCost printed byte event
      false fuel ceiling steps s caller m w := by
  let sTick:=scanTickStore env.toScanRuntime s fuel steps
  let f:=evlisSavedFrame env.inst (mapPtr sigma parentArguments) (mapPtr sigma environment)
    (mapPtr sigma expression) (mapPtr sigma outerArguments)
  have positive : 0<fuel := by omega
  have tickState : RawRecordEvaluationState env bounds actual before (fuel-1) (steps+BitVec.ofNat 32 1)
      pending hits sTick m dynamic :=
    ⟨inputs.state.runtime.afterTick positive,inputs.state.memory,inputs.state.nameMemory,inputs.state.pages,inputs.state.records,inputs.state.fields⟩
  have headBase : RawRecordExactEvaluationInputs env bounds actual headEvents (1+evalHeadCost) ceiling before
      fuel steps pending hits s caller m w dynamic :=
    (show RawRecordExactEvaluationInputs env bounds actual (headEvents++[]) (1+evalHeadCost+6) ceiling before
      fuel steps pending hits s caller m w dynamic from by simpa only [List.append_nil] using inputs).tracePrefix (by omega)
  have headInputs:=headBase.afterSilent tickState (EvaluationEffects.hit w 6)
    (used:=1) (childCost:=evalHeadCost) (by omega) (childCaller:=f) rfl
  obtain ⟨actualPrefix,tauPrefix,pairedPrefix,savedPrefix,_,sPrefix,mPrefix,wPrefix,pendingPrefix,hitsPrefix,dynamicPrefix,
      headRun,prefixState,prefixHeap,prefixAtoms,prefixEncoded,prefixGrowth,prefixEffects,prefixInput⟩:=
    headIH actual sigma (fuel-1) (steps+BitVec.ofNat 32 1) pending hits sTick m f (hitWorld w 6) dynamic paired headInputs
  have fuelHead : fuel-1-evalHeadCost=fuel-(1+evalHeadCost) := by omega
  have stepsHead : steps+BitVec.ofNat 32 1+BitVec.ofNat 32 evalHeadCost=steps+BitVec.ofNat 32 (1+evalHeadCost) := by
    rw [BitVec.add_assoc,←BitVec.ofNat_add]
  rw [fuelHead,stepsHead] at prefixState
  let f4:=setLocalFrame f 4 (.int32 (runtimeWord (mapPtr tauPrefix headValue)))
  have headActual : EvaluationEffects w wPrefix headEvents := by
    simpa only [List.nil_append] using (EvaluationEffects.hit w 6).trans prefixEffects
  have tailInputs:=
    (show RawRecordExactEvaluationInputs env bounds actual (headEvents++[]) (1+evalHeadCost+6) ceiling before
      fuel steps pending hits s caller m w dynamic from by simpa only [List.append_nil] using inputs).afterPrefix
    (paired.trace pairedPrefix headTrace) headActual prefixState prefixHeap prefixAtoms prefixGrowth
    (used:=1+evalHeadCost) (childCost:=6) (by omega) (childCaller:=f4) rfl
  have childOldEnvironment : OldPtr mid.data.next environment := by cases environment <;> simp_all only [OldPtr] <;> omega
  have output : wPrefix.output.length=w.output.length+(headEvents.filterMap biosOutput).length := by
    rw [headActual.output,List.length_append]
  have events : wPrefix.events.length=w.events.length+headEvents.length := by
    rw [headActual.events,List.length_append,List.length_map]
  have tailFailure:=paired_precise_evlis_quote_print_cons_tail_host_limit_failure env bounds b printer bindings names effects mid index arguments environment quoted rest head quoteIndex valueIndex tailIndex offset cellTail cellFound tailFound ceiling node different found quote selected childOldEnvironment oldValue allocationBound
    middle headRequests headCost headSource printed byte tailName spelling event outerArguments savedTail outerDifferent outerFound
    actualPrefix tauPrefix (fuel-(1+evalHeadCost)) (steps+BitVec.ofNat 32 (1+evalHeadCost)) pendingPrefix hitsPrefix
    sPrefix mPrefix f4 wPrefix dynamicPrefix pairedPrefix tailInputs (by omega)
    (by simpa only [output] using outputRoom) (by simpa only [events] using eventRoom)
    (by cases event <;> simp only [Bool.false_eq_true,ite_false,ite_true] at full ⊢
        · simpa only [output] using full
        · simpa only [events] using full)
  obtain ⟨actual1,rho,s1,m1,w1,pending1,hits1,dynamic1,paired1,childSaved,state1,heap1,atoms1,growth1,effects1,input1,
    sHead,wHead,headState,headEffects,combined,headFrame,faultState,faultFrame,failed⟩:=tailFailure
  have tailSaved:=saved_pair_pointer savedPrefix oldTail
  have environmentSaved:=saved_pair_pointer savedPrefix oldEnvironment
  simp only [tailSaved,environmentSaved] at failed
  let suffix:=toEList (evlisAfterHead.drop 4)
  have code : evlisAfterHead=evlisAfterHead.take 4++evlisAfterHead.drop 4 := rfl
  have prepared:=evlis_saved_tail_arguments sPrefix env.inst (mapPtr sigma parentArguments) (mapPtr sigma environment)
    (mapPtr sigma expression) (mapPtr sigma outerArguments) (mapPtr tauPrefix headValue)
  have preparedRest : ReduceTrans (sPrefix,f,[const32 (runtimeWord (mapPtr tauPrefix headValue))]++toEList evlisAfterHead)
      (sPrefix,f4,[const32 (runtimeWord (mapPtr sigma outerArguments)),const32 (runtimeWord (mapPtr sigma environment)),
        .basic (.call 17)]++suffix) := by
    rw [code]
    simpa only [ReduceTrans,ReduceTuple,toEList,List.map_append,List.append_assoc,f,f4,suffix] using reduceTrans_append prepared suffix
  obtain ⟨_,prepareRun,_⟩:=browser_run_of_reduceTrans preparedRest b wPrefix
  have firstBody:=browser_run_trans (browser_run_append headRun (toEList evlisAfterHead)) prepareRun
  have actualFound:=paired_original_fetch paired.heap paired.included paired.atoms inputs.state parentFound
  have actualDifferent : mapPtr sigma parentArguments≠.atom 0 := by
    cases parentArguments with
    | atom value => simpa only [mapPtr,Ptr.atom.injEq] using parentDifferent
    | cell address => intro impossible;cases impossible
  obtain ⟨_,entryRun⟩:=RepairedReader.evlis_head_call_prefix env actual fuel before.finish steps
    (BitVec.ofNat 32 actual.cache.toNat) pending (BitVec.ofNat 32 bounds.scratch) hits s m caller b w
    (mapPtr sigma parentArguments) (mapPtr sigma environment) (mapPtr sigma expression) (mapPtr sigma outerArguments)
    inputs.state.runtime inputs.state.memory positive inputs.instanceEq actualDifferent actualFound
  have wrapped:=((((failed.append suffix).before firstBody).label 1 []).native caller 1).before entryRun
  have fuelEq : fuel-(1+evalHeadCost)-6=fuel-(1+evalHeadCost+6) := by omega
  have stepsEq : steps+BitVec.ofNat 32 (1+evalHeadCost)+BitVec.ofNat 32 6=steps+BitVec.ofNat 32 (1+evalHeadCost+6) := by
    rw [BitVec.add_assoc,←BitVec.ofNat_add]
  rw [fuelEq,stepsEq] at state1 headState faultState faultFrame wrapped
  have fullEffects:=headActual.trans effects1
  have combinedEffects:=headActual.trans combined
  simp only [List.append_nil] at fullEffects combinedEffects
  have saved:=saved_pair_map_trans savedPrefix (saved_pair_map_mono frontier childSaved)
  refine ⟨actualPrefix,tauPrefix,sPrefix,mPrefix,wPrefix,pendingPrefix,hitsPrefix,dynamicPrefix,pairedPrefix,savedPrefix,prefixState,
    prefixHeap,prefixAtoms,prefixEncoded,prefixGrowth,headActual,?_,actual1,rho,s1,m1,w1,pending1,hits1,dynamic1,
    paired1,saved,childSaved,growth1,effects1,state1,heap1,atoms1,Nat.le_trans prefixGrowth growth1,fullEffects,input1,
    sHead,wHead,headState,headEffects,combinedEffects,headFrame,faultState,faultFrame,wrapped⟩
  rw [pairedPrefix.world];exact prefixInput

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evlis_completed_head_print_dotted_tail_host_limit_failure
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evlis_completed_head_print_cons_tail_host_limit_failure
