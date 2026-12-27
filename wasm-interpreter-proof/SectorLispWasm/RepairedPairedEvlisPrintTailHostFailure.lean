import SectorLispWasm.RepairedPairedOrdinaryPrintTailHostFailure
import SectorLispWasm.RepairedPairedPreciseEvlisFailure

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm
set_option maxHeartbeats 4000000

/-- Full original-paired Evlis/PRINT prefix, successful PRINT head and fault
observations at the given actual enclosing call. This is an observation contract,
not an execution theorem or an assumption that any future target run exists. -/
def PairedEnclosingPrintTailHostFaultResult (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (printer : ListRuntime) (source out : AssemblyLisp.EvalState) (sigma : Nat → Nat) (names : SourceNames)
    (initialCode : List AdministrativeInstruction) (firstEvents : List X86.BiosEvent) (headRequests : List X86.TeletypeRequest)
    (headCost : Nat) (printed : List X86.Byte) (byte : X86.Byte) (event dotted : Bool)
    (cost fuel : Nat) (ceiling : EvaluationCeiling) (steps : I32)
    (s : StoreRecord) (caller : Frame) (m : Memory) (w : HostWorld) : Prop :=
  ∃ actual tau s1 m1 w1 pending1 hits1 dynamic1,
    PairedEvaluationState out actual tau names ∧ SavedPairMap source.data.next sigma tau ∧
    RawRecordEvaluationState env bounds actual names (fuel-cost) (steps+BitVec.ofNat 32 cost)
      pending1 hits1 s1 m1 dynamic1 ∧ actual.data.next≤ceiling.heap ∧ names.finish≤ceiling.atoms ∧
    lengthMem m≤lengthMem m1 ∧ EvaluationEffects w w1 firstEvents ∧ ScanInput w1 out.world.keys ∧
    ∃ sHead wHead,
      RawRecordEvaluationState env bounds actual names (fuel-cost-(headCost+3))
        (steps+BitVec.ofNat 32 cost+BitVec.ofNat 32 (headCost+3)) pending1 hits1 sHead m1 dynamic1 ∧
      PrintEffects w1 wHead (AssemblyPrinter.characterRequests browserPrintContext 40++headRequests) ∧
      EvaluationEffects w wHead (firstEvents++(AssemblyPrinter.characterRequests browserPrintContext 40++headRequests).map X86.BiosEvent.teletype) ∧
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
      BrowserFailedExecution b ⟨s,caller,initialCode,w⟩ fault

/-- Actual Evlis17 tick/current original argument fetch/hit6 constructs its
ordinary Eval22 head, genuine QUOTE/NIL/alloc12 and full PRINT successful head
then dotted tail host fault. No child/head IH or future target source/run/failure;
all THREE raw states, maps, counters, earlier I/O and suspended tails survive. -/
theorem paired_precise_evlis_quote_print_dotted_tail_host_limit_failure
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
    (outerArguments savedTail : Ptr) (outerDifferent : outerArguments≠.atom 0)
    (outerFound : AssemblyLisp.fetch st outerArguments=some (.cell index,savedTail))
    (actual : AssemblyLisp.EvalState) (sigma : Nat → Nat) (fuel : Nat) (steps pending hits : I32)
    (s : StoreRecord) (m : Memory) (caller : Frame) (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (paired : PairedEvaluationState st actual sigma names)
    (inputs : RawRecordExactEvaluationInputs env bounds actual [] 6 ceiling names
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
    PairedEnclosingPrintTailHostFaultResult env bounds b printer st (AssemblyLisp.alloc st (.cell valueIndex) (.atom 0))
      sigma names (RepairedReader.evaluationCall 17 (mapPtr sigma outerArguments) (mapPtr sigma environment) caller)
      [] headRequests headCost printed byte event true 6 fuel ceiling steps s caller m w := by
  let sTick:=scanTickStore env.toScanRuntime s fuel steps
  let f:=evlisSavedFrame env.inst (mapPtr sigma outerArguments) (mapPtr sigma environment)
    (.cell (sigma index)) (mapPtr sigma savedTail)
  have positive : 0<fuel := by omega
  have tickState : RawRecordEvaluationState env bounds actual names (fuel-1) (steps+BitVec.ofNat 32 1)
      pending hits sTick m dynamic :=
    ⟨inputs.state.runtime.afterTick positive,inputs.state.memory,inputs.state.nameMemory,inputs.state.pages,inputs.state.records,inputs.state.fields⟩
  have childInputs:=inputs.afterSilent tickState (EvaluationEffects.hit w 6)
    (used:=1) (childCost:=5) (by omega) (childCaller:=f) rfl
  have ordinary:=paired_precise_ordinary_quote_print_dotted_tail_host_limit_failure env bounds b printer bindings names effects st index arguments environment quoted rest head quoteIndex valueIndex offset cellFound tailDifferent ceiling node different found quote selected oldEnvironment oldValue allocationBound
    middle headRequests headCost headSource printed byte tailName spelling event actual sigma (fuel-1) (steps+BitVec.ofNat 32 1)
    pending hits sTick m f (hitWorld w 6) dynamic paired childInputs (by omega)
    (by simpa only [hitWorld] using outputRoom) (by simpa only [hitWorld] using eventRoom) (by simpa only [hitWorld] using full)
  obtain ⟨actual1,tau,s1,m1,w1,pending1,hits1,dynamic1,paired1,saved1,state1,heap1,atoms1,growth1,effects1,input1,
    sHead,wHead,headState,headEffects,combined,headFrame,faultState,faultFrame,failed⟩:=ordinary
  have actualOuter:=paired_original_fetch paired.heap paired.included paired.atoms inputs.state outerFound
  have actualDifferent : mapPtr sigma outerArguments≠.atom 0 := by
    cases outerArguments with
    | atom value => simpa only [mapPtr,Ptr.atom.injEq] using outerDifferent
    | cell address => intro impossible;cases impossible
  obtain ⟨_,entryRun⟩:=RepairedReader.evlis_head_call_prefix env actual fuel names.finish steps
    (BitVec.ofNat 32 actual.cache.toNat) pending (BitVec.ofNat 32 bounds.scratch) hits s m caller b w
    (mapPtr sigma outerArguments) (mapPtr sigma environment) (.cell (sigma index)) (mapPtr sigma savedTail)
    inputs.state.runtime inputs.state.memory positive inputs.instanceEq actualDifferent actualOuter
  have wrapped:=(((failed.append (toEList evlisAfterHead)).label 1 []).native caller 1).before entryRun
  have effects:=(EvaluationEffects.hit w 6).trans effects1
  have combinedEffects:=(EvaluationEffects.hit w 6).trans combined
  simp only [List.nil_append] at effects combinedEffects
  have fuelEq : fuel-1-5=fuel-6 := by omega
  have stepsEq : steps+BitVec.ofNat 32 1+BitVec.ofNat 32 5=steps+BitVec.ofNat 32 6 := by
    rw [BitVec.add_assoc,←BitVec.ofNat_add]
  rw [fuelEq,stepsEq] at state1 headState faultState faultFrame wrapped
  exact ⟨actual1,tau,s1,m1,w1,pending1,hits1,dynamic1,paired1,saved1,state1,heap1,atoms1,growth1,effects,input1,
    sHead,wHead,headState,headEffects,combinedEffects,headFrame,faultState,faultFrame,wrapped⟩

/-- Actual Evlis17 tick/current original argument fetch/hit6 constructs its
ordinary Eval22 head, genuine QUOTE/NIL/alloc12 and full PRINT successful head
then cons tail host fault. No child/head IH or future target source/run/failure;
all THREE raw states, maps, counters, earlier I/O and suspended tails survive. -/
theorem paired_precise_evlis_quote_print_cons_tail_host_limit_failure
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
    (outerArguments savedTail : Ptr) (outerDifferent : outerArguments≠.atom 0)
    (outerFound : AssemblyLisp.fetch st outerArguments=some (.cell index,savedTail))
    (actual : AssemblyLisp.EvalState) (sigma : Nat → Nat) (fuel : Nat) (steps pending hits : I32)
    (s : StoreRecord) (m : Memory) (caller : Frame) (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (paired : PairedEvaluationState st actual sigma names)
    (inputs : RawRecordExactEvaluationInputs env bounds actual [] 6 ceiling names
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
    PairedEnclosingPrintTailHostFaultResult env bounds b printer st (AssemblyLisp.alloc st (.cell valueIndex) (.atom 0))
      sigma names (RepairedReader.evaluationCall 17 (mapPtr sigma outerArguments) (mapPtr sigma environment) caller)
      [] headRequests headCost printed byte event false 6 fuel ceiling steps s caller m w := by
  let sTick:=scanTickStore env.toScanRuntime s fuel steps
  let f:=evlisSavedFrame env.inst (mapPtr sigma outerArguments) (mapPtr sigma environment)
    (.cell (sigma index)) (mapPtr sigma savedTail)
  have positive : 0<fuel := by omega
  have tickState : RawRecordEvaluationState env bounds actual names (fuel-1) (steps+BitVec.ofNat 32 1)
      pending hits sTick m dynamic :=
    ⟨inputs.state.runtime.afterTick positive,inputs.state.memory,inputs.state.nameMemory,inputs.state.pages,inputs.state.records,inputs.state.fields⟩
  have childInputs:=inputs.afterSilent tickState (EvaluationEffects.hit w 6)
    (used:=1) (childCost:=5) (by omega) (childCaller:=f) rfl
  have ordinary:=paired_precise_ordinary_quote_print_cons_tail_host_limit_failure env bounds b printer bindings names effects st index arguments environment quoted rest head quoteIndex valueIndex tailIndex offset cellTail cellFound tailFound ceiling node different found quote selected oldEnvironment oldValue allocationBound
    middle headRequests headCost headSource printed byte tailName spelling event actual sigma (fuel-1) (steps+BitVec.ofNat 32 1)
    pending hits sTick m f (hitWorld w 6) dynamic paired childInputs (by omega)
    (by simpa only [hitWorld] using outputRoom) (by simpa only [hitWorld] using eventRoom) (by simpa only [hitWorld] using full)
  obtain ⟨actual1,tau,s1,m1,w1,pending1,hits1,dynamic1,paired1,saved1,state1,heap1,atoms1,growth1,effects1,input1,
    sHead,wHead,headState,headEffects,combined,headFrame,faultState,faultFrame,failed⟩:=ordinary
  have actualOuter:=paired_original_fetch paired.heap paired.included paired.atoms inputs.state outerFound
  have actualDifferent : mapPtr sigma outerArguments≠.atom 0 := by
    cases outerArguments with
    | atom value => simpa only [mapPtr,Ptr.atom.injEq] using outerDifferent
    | cell address => intro impossible;cases impossible
  obtain ⟨_,entryRun⟩:=RepairedReader.evlis_head_call_prefix env actual fuel names.finish steps
    (BitVec.ofNat 32 actual.cache.toNat) pending (BitVec.ofNat 32 bounds.scratch) hits s m caller b w
    (mapPtr sigma outerArguments) (mapPtr sigma environment) (.cell (sigma index)) (mapPtr sigma savedTail)
    inputs.state.runtime inputs.state.memory positive inputs.instanceEq actualDifferent actualOuter
  have wrapped:=(((failed.append (toEList evlisAfterHead)).label 1 []).native caller 1).before entryRun
  have effects:=(EvaluationEffects.hit w 6).trans effects1
  have combinedEffects:=(EvaluationEffects.hit w 6).trans combined
  simp only [List.nil_append] at effects combinedEffects
  have fuelEq : fuel-1-5=fuel-6 := by omega
  have stepsEq : steps+BitVec.ofNat 32 1+BitVec.ofNat 32 5=steps+BitVec.ofNat 32 6 := by
    rw [BitVec.add_assoc,←BitVec.ofNat_add]
  rw [fuelEq,stepsEq] at state1 headState faultState faultFrame wrapped
  exact ⟨actual1,tau,s1,m1,w1,pending1,hits1,dynamic1,paired1,saved1,state1,heap1,atoms1,growth1,effects,input1,
    sHead,wHead,headState,headEffects,combinedEffects,headFrame,faultState,faultFrame,wrapped⟩

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evlis_quote_print_dotted_tail_host_limit_failure
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evlis_quote_print_cons_tail_host_limit_failure
