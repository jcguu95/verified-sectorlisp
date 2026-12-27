import SectorLispWasm.RepairedPairedApplyPrintTailHostFailure
import SectorLispWasm.RepairedPairedApplicationPrintCellHostFailure

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm

set_option maxHeartbeats 4000000

/-- SAME precise Evlis prefix with arbitrary ordered READ/PRINT events, then
full Apply19/PRINT28 successful head and a dotted/cell-tail host failure.
All THREE raw stores, current pair/map, memory growth, consumed input, exact
counters, earlier I/O and PRINT frames survive. Collector16/setLocal5 and every
unexecuted parent/object/list/decoder/return continuation stay suspended. -/
def PairedApplicationPrintTailHostFaultResult (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (printer : ListRuntime) (source out : AssemblyLisp.EvalState) (sigma : Nat → Nat) (names : SourceNames)
    (arguments environment values : Ptr) (firstEvents : List X86.BiosEvent) (headRequests : List X86.TeletypeRequest)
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
      PrintEffects w1 wHead ((if values=.atom 0 then AssemblyPrinter.characterRequests browserPrintContext 13 else [])++
        (AssemblyPrinter.characterRequests browserPrintContext 40++headRequests)) ∧
      EvaluationEffects w wHead (firstEvents++((if values=.atom 0 then AssemblyPrinter.characterRequests browserPrintContext 13 else [])++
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
      BrowserFailedExecution b ⟨s,caller,RepairedReader.applicationCall (.atom 28) (mapPtr sigma arguments)
        (mapPtr sigma environment) caller,w⟩ fault

/-- Actual application20 constructs SAME precise Evlis with ANY ordered
READ/PRINT events/current returned heap-map-raw state, BOTH original NIL/non-NIL markers then source-generated
full Apply19/PRINT28 successful head and dotted tail atomic host failure.
One explicit precise Evlis success IH; no second/head IH, target source/run,
DX agreement/fitting alias/future failure/successor raw state. All counters,
consumed input, THREE raw stores, earlier I/O and pending contexts retained. -/
theorem paired_precise_application_print_dotted_tail_host_limit_failure
    (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (printer : ListRuntime) (bindings : RepairedReader.EvaluatorPrintBindings env printer)
    (before names : SourceNames) (st out : AssemblyLisp.EvalState)
    (arguments environment values : Ptr) (index offset : Nat) (head tail : Ptr)
    (cellFound : out.data.heap index=some (head,.atom offset)) (tailDifferent : offset≠0)
    (firstEvents : List X86.BiosEvent) (cost : Nat) (ceiling : EvaluationCeiling)
    (oldEnvironment : OldPtr st.data.next environment)
    (found : AssemblyLisp.fetch out values=some (.cell index,tail))
    (firstIH : PairedPreciseEvaluationSimulation env bounds b st out before names values firstEvents cost ceiling
      (fun sigma => RepairedReader.evaluationCall 17 (mapPtr sigma arguments) (mapPtr sigma environment)))
    (middle : AssemblyPrinter.PrintRegisters) (headRequests : List X86.TeletypeRequest) (headCost : Nat)
    (headSource : PrintObjectCost browserPrintContext out names.spelling head
      (AssemblyPrinter.putCharacter (printMarkerRegisters ⟨28,X86.encodePtr environment⟩ values) 40) middle headRequests headCost)
    (printed : List X86.Byte) (byte : X86.Byte) (tailName : List X86.Byte)
    (spelling : names.spelling offset=some (printed++byte::tailName)) (event : Bool)
    (actual : AssemblyLisp.EvalState) (sigma : Nat → Nat) (fuel : Nat) (steps pending hits : I32)
    (s : StoreRecord) (m : Memory) (caller : Frame) (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (paired : PairedEvaluationState st actual sigma before)
    (inputs : RawRecordExactEvaluationInputs env bounds actual firstEvents cost ceiling before
      fuel steps pending hits s caller m w dynamic)
    (enough : cost+headCost+3+(printed.length+2)≤fuel)
    (outputRoom : w.output.length+(firstEvents.filterMap biosOutput).length+(if values=.atom 0 then (AssemblyPrinter.characterRequests browserPrintContext 13).length else 0)+(AssemblyPrinter.characterRequests browserPrintContext 40).length+headRequests.length+1+
      (AssemblyPrinter.nameRequests browserPrintContext printed).length+
      (if event then 1 else 0)≤262144)
    (eventRoom : w.events.length+firstEvents.length+(if values=.atom 0 then (AssemblyPrinter.characterRequests browserPrintContext 13).length else 0)+(AssemblyPrinter.characterRequests browserPrintContext 40).length+headRequests.length+1+
      (AssemblyPrinter.nameRequests browserPrintContext printed).length≤524288)
    (full : if event then 524288≤w.events.length+firstEvents.length+(if values=.atom 0 then (AssemblyPrinter.characterRequests browserPrintContext 13).length else 0)+
        (AssemblyPrinter.characterRequests browserPrintContext 40).length+headRequests.length+1+
        (AssemblyPrinter.nameRequests browserPrintContext printed).length
      else 262144≤w.output.length+(firstEvents.filterMap biosOutput).length+(if values=.atom 0 then (AssemblyPrinter.characterRequests browserPrintContext 13).length else 0)+
        (AssemblyPrinter.characterRequests browserPrintContext 40).length+headRequests.length+1+
        (AssemblyPrinter.nameRequests browserPrintContext printed).length) :
    PairedApplicationPrintTailHostFaultResult env bounds b printer st out sigma names arguments environment values
      firstEvents headRequests headCost printed byte event true cost fuel ceiling steps s caller m w := by
  let f:=RepairedReader.applicationSavedFrame env.inst (.atom 28) (mapPtr sigma arguments) (mapPtr sigma environment) st.data.next
  let rest:=toEList ([.setLocal 5]++RepairedReader.applicationCollectCall)
  obtain ⟨_,entryRun⟩:=RepairedReader.application_evlis_prefix env actual fuel before.finish steps
    (BitVec.ofNat 32 actual.cache.toNat) pending (BitVec.ofNat 32 bounds.scratch) hits s m caller b w
    (.atom 28) (mapPtr sigma arguments) (mapPtr sigma environment) inputs.state.runtime inputs.instanceEq
  rw [←paired.heap.nextEq] at entryRun
  have firstState : RawRecordEvaluationState env bounds actual before (fuel-0) (steps+BitVec.ofNat 32 0)
      pending hits s m dynamic := by simpa using inputs.state
  have firstInputs:=inputs.afterSilent firstState (EvaluationEffects.hit w 4)
    (used:=0) (childCost:=cost) (by omega) (childCaller:=f) rfl
  simp only [Nat.sub_zero,BitVec.add_zero] at firstInputs
  obtain ⟨actual1,tau,paired1,saved1,_,s1,m1,w1,pending1,hits1,dynamic1,firstRun,state1,heap1,atoms1,
      encoded1,growth1,effects1,input1⟩:=
    firstIH actual sigma fuel steps pending hits s m f (hitWorld w 4) dynamic paired firstInputs
  let f4:=RepairedReader.applicationValuesFrame env.inst (.atom 28) (mapPtr sigma arguments) (mapPtr sigma environment)
    st.data.next (mapPtr tau values)
  have actualFirst : EvaluationEffects w w1 firstEvents := by
    simpa only [List.nil_append] using (EvaluationEffects.hit w 4).trans effects1
  have output : w1.output.length=w.output.length+(firstEvents.filterMap biosOutput).length := by
    rw [actualFirst.output,List.length_append]
  have events : w1.events.length=w.events.length+firstEvents.length := by
    rw [actualFirst.events,List.length_append,List.length_map]
  have noMutations : w1.mutations=[] := actualFirst.mutations.trans inputs.noMutations
  have nilEq : mapPtr tau values=.atom 0 ↔ values=.atom 0 := by cases values <;> simp [mapPtr]
  have markerBytes : (characterBytes (extendedByte (13 : X86.Byte))).length=
      (AssemblyPrinter.characterRequests browserPrintContext (13 : X86.Byte)).length := by decide
  have markerOutput : (printMarkerWorld w1 (mapPtr tau values)).output.length=
      w1.output.length+(if values=.atom 0 then (AssemblyPrinter.characterRequests browserPrintContext 13).length else 0) := by
    simp only [printMarkerWorld,nilEq]
    split <;> simp only [characterWorld,hitWorld,List.length_append,markerBytes,Nat.add_zero]
  have markerEvents : (printMarkerWorld w1 (mapPtr tau values)).events.length=
      w1.events.length+(if values=.atom 0 then (AssemblyPrinter.characterRequests browserPrintContext 13).length else 0) := by
    simp only [printMarkerWorld,nilEq]
    split <;> simp only [characterWorld,hitWorld,List.length_append,List.length_map,markerBytes,Nat.add_zero]
  obtain ⟨sHead,wHead,headState,headEffects,headFrame,faultState,faultFrame,failed⟩:=
    paired_raw_apply_print_original_head_dotted_host_limit_failure env bounds printer b bindings out actual1 tau names values environment
      index head offset tail middle headRequests headCost cellFound tailDifferent found headSource printed byte tailName event spelling
      (fuel-cost) (steps+BitVec.ofNat 32 cost) pending1 hits1 s1 m1 f4 w1 dynamic1 paired1 state1 rfl
      (by omega) noMutations
      (by simp only [nilEq,markerBytes];rw [output];omega)
      (by simp only [nilEq,markerBytes];rw [events];omega)
      (by rw [markerOutput,output];exact outputRoom)
      (by rw [markerEvents,events];exact eventRoom)
      (by cases event <;> simp only [Bool.false_eq_true,ite_false,ite_true] at full ⊢
          · rw [markerOutput,output];exact full
          · rw [markerEvents,events];exact full)
  simp only [nilEq] at headEffects
  have combined:=actualFirst.trans (EvaluationEffects.ofPrint headEffects)
  have environmentSaved:=saved_pair_pointer saved1 oldEnvironment
  simp only [environmentSaved] at failed
  obtain ⟨_,saveValues,_⟩:=browser_run_of_reduceTrans
    (RepairedReader.application_apply_arguments env s1 (.atom 28) (mapPtr sigma arguments) (mapPtr sigma environment)
      (mapPtr tau values) st.data.next) b w1
  have firstBody:=browser_run_trans (browser_run_append firstRun (toEList RepairedReader.applicationAfterEvlis)) saveValues
  have wrapped:=((((failed.append rest).before firstBody).label 1 []).native caller 1).before entryRun
  refine ⟨actual1,tau,s1,m1,w1,pending1,hits1,dynamic1,paired1,saved1,state1,heap1,atoms1,growth1,actualFirst,?_,
    sHead,wHead,headState,headEffects,combined,headFrame,faultState,faultFrame,wrapped⟩
  rw [paired1.world];exact input1

/-- Actual application20 constructs SAME precise Evlis with ANY ordered
READ/PRINT events/current returned heap-map-raw state, BOTH original NIL/non-NIL markers then source-generated
full Apply19/PRINT28 successful head and cons tail atomic host failure.
One explicit precise Evlis success IH; no second/head IH, target source/run,
DX agreement/fitting alias/future failure/successor raw state. All counters,
consumed input, THREE raw stores, earlier I/O and pending contexts retained. -/
theorem paired_precise_application_print_cons_tail_host_limit_failure
    (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (printer : ListRuntime) (bindings : RepairedReader.EvaluatorPrintBindings env printer)
    (before names : SourceNames) (st out : AssemblyLisp.EvalState)
    (arguments environment values : Ptr) (index tailIndex offset : Nat) (head cellTail tail : Ptr)
    (cellFound : out.data.heap index=some (head,.cell tailIndex))
    (tailFound : out.data.heap tailIndex=some (.atom offset,cellTail))
    (firstEvents : List X86.BiosEvent) (cost : Nat) (ceiling : EvaluationCeiling)
    (oldEnvironment : OldPtr st.data.next environment)
    (found : AssemblyLisp.fetch out values=some (.cell index,tail))
    (firstIH : PairedPreciseEvaluationSimulation env bounds b st out before names values firstEvents cost ceiling
      (fun sigma => RepairedReader.evaluationCall 17 (mapPtr sigma arguments) (mapPtr sigma environment)))
    (middle : AssemblyPrinter.PrintRegisters) (headRequests : List X86.TeletypeRequest) (headCost : Nat)
    (headSource : PrintObjectCost browserPrintContext out names.spelling head
      (AssemblyPrinter.putCharacter (printMarkerRegisters ⟨28,X86.encodePtr environment⟩ values) 40) middle headRequests headCost)
    (printed : List X86.Byte) (byte : X86.Byte) (tailName : List X86.Byte)
    (spelling : names.spelling offset=some (printed++byte::tailName)) (event : Bool)
    (actual : AssemblyLisp.EvalState) (sigma : Nat → Nat) (fuel : Nat) (steps pending hits : I32)
    (s : StoreRecord) (m : Memory) (caller : Frame) (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (paired : PairedEvaluationState st actual sigma before)
    (inputs : RawRecordExactEvaluationInputs env bounds actual firstEvents cost ceiling before
      fuel steps pending hits s caller m w dynamic)
    (enough : cost+headCost+3+(printed.length+3)≤fuel)
    (outputRoom : w.output.length+(firstEvents.filterMap biosOutput).length+(if values=.atom 0 then (AssemblyPrinter.characterRequests browserPrintContext 13).length else 0)+(AssemblyPrinter.characterRequests browserPrintContext 40).length+headRequests.length+1+
      (AssemblyPrinter.nameRequests browserPrintContext printed).length+
      (if event then 1 else 0)≤262144)
    (eventRoom : w.events.length+firstEvents.length+(if values=.atom 0 then (AssemblyPrinter.characterRequests browserPrintContext 13).length else 0)+(AssemblyPrinter.characterRequests browserPrintContext 40).length+headRequests.length+1+
      (AssemblyPrinter.nameRequests browserPrintContext printed).length≤524288)
    (full : if event then 524288≤w.events.length+firstEvents.length+(if values=.atom 0 then (AssemblyPrinter.characterRequests browserPrintContext 13).length else 0)+
        (AssemblyPrinter.characterRequests browserPrintContext 40).length+headRequests.length+1+
        (AssemblyPrinter.nameRequests browserPrintContext printed).length
      else 262144≤w.output.length+(firstEvents.filterMap biosOutput).length+(if values=.atom 0 then (AssemblyPrinter.characterRequests browserPrintContext 13).length else 0)+
        (AssemblyPrinter.characterRequests browserPrintContext 40).length+headRequests.length+1+
        (AssemblyPrinter.nameRequests browserPrintContext printed).length) :
    PairedApplicationPrintTailHostFaultResult env bounds b printer st out sigma names arguments environment values
      firstEvents headRequests headCost printed byte event false cost fuel ceiling steps s caller m w := by
  let f:=RepairedReader.applicationSavedFrame env.inst (.atom 28) (mapPtr sigma arguments) (mapPtr sigma environment) st.data.next
  let rest:=toEList ([.setLocal 5]++RepairedReader.applicationCollectCall)
  obtain ⟨_,entryRun⟩:=RepairedReader.application_evlis_prefix env actual fuel before.finish steps
    (BitVec.ofNat 32 actual.cache.toNat) pending (BitVec.ofNat 32 bounds.scratch) hits s m caller b w
    (.atom 28) (mapPtr sigma arguments) (mapPtr sigma environment) inputs.state.runtime inputs.instanceEq
  rw [←paired.heap.nextEq] at entryRun
  have firstState : RawRecordEvaluationState env bounds actual before (fuel-0) (steps+BitVec.ofNat 32 0)
      pending hits s m dynamic := by simpa using inputs.state
  have firstInputs:=inputs.afterSilent firstState (EvaluationEffects.hit w 4)
    (used:=0) (childCost:=cost) (by omega) (childCaller:=f) rfl
  simp only [Nat.sub_zero,BitVec.add_zero] at firstInputs
  obtain ⟨actual1,tau,paired1,saved1,_,s1,m1,w1,pending1,hits1,dynamic1,firstRun,state1,heap1,atoms1,
      encoded1,growth1,effects1,input1⟩:=
    firstIH actual sigma fuel steps pending hits s m f (hitWorld w 4) dynamic paired firstInputs
  let f4:=RepairedReader.applicationValuesFrame env.inst (.atom 28) (mapPtr sigma arguments) (mapPtr sigma environment)
    st.data.next (mapPtr tau values)
  have actualFirst : EvaluationEffects w w1 firstEvents := by
    simpa only [List.nil_append] using (EvaluationEffects.hit w 4).trans effects1
  have output : w1.output.length=w.output.length+(firstEvents.filterMap biosOutput).length := by
    rw [actualFirst.output,List.length_append]
  have events : w1.events.length=w.events.length+firstEvents.length := by
    rw [actualFirst.events,List.length_append,List.length_map]
  have noMutations : w1.mutations=[] := actualFirst.mutations.trans inputs.noMutations
  have nilEq : mapPtr tau values=.atom 0 ↔ values=.atom 0 := by cases values <;> simp [mapPtr]
  have markerBytes : (characterBytes (extendedByte (13 : X86.Byte))).length=
      (AssemblyPrinter.characterRequests browserPrintContext (13 : X86.Byte)).length := by decide
  have markerOutput : (printMarkerWorld w1 (mapPtr tau values)).output.length=
      w1.output.length+(if values=.atom 0 then (AssemblyPrinter.characterRequests browserPrintContext 13).length else 0) := by
    simp only [printMarkerWorld,nilEq]
    split <;> simp only [characterWorld,hitWorld,List.length_append,markerBytes,Nat.add_zero]
  have markerEvents : (printMarkerWorld w1 (mapPtr tau values)).events.length=
      w1.events.length+(if values=.atom 0 then (AssemblyPrinter.characterRequests browserPrintContext 13).length else 0) := by
    simp only [printMarkerWorld,nilEq]
    split <;> simp only [characterWorld,hitWorld,List.length_append,List.length_map,markerBytes,Nat.add_zero]
  obtain ⟨sHead,wHead,headState,headEffects,headFrame,faultState,faultFrame,failed⟩:=
    paired_raw_apply_print_original_head_cons_host_limit_failure env bounds printer b bindings out actual1 tau names values environment
      index tailIndex head cellTail offset tail middle headRequests headCost cellFound tailFound found headSource printed byte tailName event spelling
      (fuel-cost) (steps+BitVec.ofNat 32 cost) pending1 hits1 s1 m1 f4 w1 dynamic1 paired1 state1 rfl
      (by omega) noMutations
      (by simp only [nilEq,markerBytes];rw [output];omega)
      (by simp only [nilEq,markerBytes];rw [events];omega)
      (by rw [markerOutput,output];exact outputRoom)
      (by rw [markerEvents,events];exact eventRoom)
      (by cases event <;> simp only [Bool.false_eq_true,ite_false,ite_true] at full ⊢
          · rw [markerOutput,output];exact full
          · rw [markerEvents,events];exact full)
  simp only [nilEq] at headEffects
  have combined:=actualFirst.trans (EvaluationEffects.ofPrint headEffects)
  have environmentSaved:=saved_pair_pointer saved1 oldEnvironment
  simp only [environmentSaved] at failed
  obtain ⟨_,saveValues,_⟩:=browser_run_of_reduceTrans
    (RepairedReader.application_apply_arguments env s1 (.atom 28) (mapPtr sigma arguments) (mapPtr sigma environment)
      (mapPtr tau values) st.data.next) b w1
  have firstBody:=browser_run_trans (browser_run_append firstRun (toEList RepairedReader.applicationAfterEvlis)) saveValues
  have wrapped:=((((failed.append rest).before firstBody).label 1 []).native caller 1).before entryRun
  refine ⟨actual1,tau,s1,m1,w1,pending1,hits1,dynamic1,paired1,saved1,state1,heap1,atoms1,growth1,actualFirst,?_,
    sHead,wHead,headState,headEffects,combined,headFrame,faultState,faultFrame,wrapped⟩
  rw [paired1.world];exact input1

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_application_print_dotted_tail_host_limit_failure
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_application_print_cons_tail_host_limit_failure
