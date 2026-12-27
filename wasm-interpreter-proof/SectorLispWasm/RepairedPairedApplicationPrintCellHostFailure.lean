import SectorLispWasm.RepairedPrintFaultState
import SectorLispWasm.RepairedRawPrintCellHostFailure
import SectorLispWasm.RepairedPairedPreciseQuotedReadAbort

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm

set_option maxHeartbeats 4000000

/-- The real Evlis prefix returns its paired heap/map/raw memory and exact I/O;
Apply19 then reaches the concrete PRINT host fault. Collector16 and the parent
setLocal5/return remain suspended. Both the prefix state and failure store retain
the full raw-record invariant. This is a failure result, not a normal return. -/
def PairedApplicationPrintCellHostFaultResult (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (printer : ListRuntime) (source out : AssemblyLisp.EvalState) (sigma : Nat → Nat) (names : SourceNames)
    (arguments environment values : Ptr) (printed : List X86.Byte) (byte : X86.Byte) (event : Bool)
    (cost fuel : Nat) (ceiling : EvaluationCeiling) (steps : I32)
    (s : StoreRecord) (caller : Frame) (m : Memory) (w : HostWorld) : Prop :=
  ∃ actual tau s1 m1 w1 pending1 hits1 dynamic1,
    PairedEvaluationState out actual tau names ∧ SavedPairMap source.data.next sigma tau ∧
    RawRecordEvaluationState env bounds actual names (fuel-cost) (steps+BitVec.ofNat 32 cost)
      pending1 hits1 s1 m1 dynamic1 ∧ actual.data.next≤ceiling.heap ∧ names.finish≤ceiling.atoms ∧
    lengthMem m≤lengthMem m1 ∧ EvaluationEffects w w1 [] ∧ ScanInput w1 out.world.keys ∧
    let fault:=nameHostFault event
      (printPrefixStore printer.toPrintRuntime
        (scanTickStore env.toScanRuntime s1 (fuel-cost) (steps+BitVec.ofNat 32 cost))
        (fuel-cost-1) (steps+BitVec.ofNat 32 cost+1) (printed.length+4))
      (nameWorld (hitWorld (characterWorld (printMarkerWorld (hitWorld w1 17) (mapPtr tau values)) (extendedByte 40)) 34) printed) byte
    RawRecordEvaluationState env bounds actual names (fuel-cost-(printed.length+5))
      (steps+BitVec.ofNat 32 cost+BitVec.ofNat 32 (printed.length+5))
      pending1 hits1 fault.store m1 dynamic1 ∧
    BrowserFailedExecution b ⟨s,caller,RepairedReader.applicationCall (.atom 28) (mapPtr sigma arguments)
      (mapPtr sigma environment) caller,w⟩ fault

/-- A SAME precise successful Evlis construction is followed by an actual raw
Apply19/PRINT28 fault, derived from ORIGINAL source cell/head fetch/name records. No second
IH, child failure or future run is assumed. Successful-prefix capacity is charged
separately from the failing PRINT. Initial raw/source/capacity duties are explicit. -/
theorem paired_precise_application_print_cell_host_limit_failure
    (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (printer : ListRuntime) (bindings : RepairedReader.EvaluatorPrintBindings env printer)
    (before names : SourceNames) (st out : AssemblyLisp.EvalState)
    (arguments environment values : Ptr) (index offset : Nat) (cellTail tail : Ptr)
    (cellFound : AssemblyLisp.fetch out (.cell index)=some (.atom offset,cellTail))
    (cost : Nat) (ceiling : EvaluationCeiling)
    (oldEnvironment : OldPtr st.data.next environment) (different : values≠.atom 0)
    (found : AssemblyLisp.fetch out values=some (.cell index,tail))
    (firstIH : PairedPreciseEvaluationSimulation env bounds b st out before names values [] cost ceiling
      (fun sigma => RepairedReader.evaluationCall 17 (mapPtr sigma arguments) (mapPtr sigma environment)))
    (printed : List X86.Byte) (byte : X86.Byte) (tailName : List X86.Byte)
    (spelling : names.spelling offset=some (printed++byte::tailName)) (event : Bool)
    (actual : AssemblyLisp.EvalState) (sigma : Nat → Nat) (fuel : Nat) (steps pending hits : I32)
    (s : StoreRecord) (m : Memory) (caller : Frame) (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (paired : PairedEvaluationState st actual sigma before)
    (inputs : RawRecordExactEvaluationInputs env bounds actual [] cost ceiling before
      fuel steps pending hits s caller m w dynamic)
    (enough : cost+printed.length+5≤fuel)
    (outputRoom : w.output.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+
      (AssemblyPrinter.nameRequests browserPrintContext printed).length+
      (if event then 1 else 0)≤262144)
    (eventRoom : w.events.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+
      (AssemblyPrinter.nameRequests browserPrintContext printed).length≤524288)
    (full : if event then 524288≤(nameWorld (hitWorld (characterWorld w (extendedByte 40)) 34) printed).events.length
      else 262144≤(nameWorld (hitWorld (characterWorld w (extendedByte 40)) 34) printed).output.length) :
    PairedApplicationPrintCellHostFaultResult env bounds b printer st out sigma names arguments environment values
      printed byte event cost fuel ceiling steps s caller m w := by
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
  have actualFirst : EvaluationEffects w w1 [] := by
    simpa only [List.nil_append] using (EvaluationEffects.hit w 4).trans effects1
  have output : w1.output=w.output := by simpa using actualFirst.output
  have events : w1.events=w.events := by simpa using actualFirst.events
  have noMutations : w1.mutations=[] := actualFirst.mutations.trans inputs.noMutations
  have mappedDifferent : mapPtr tau values≠.atom 0 := by
    cases values <;> simp only [mapPtr] at different ⊢
    · exact different
    · intro impossible;cases impossible
  have actualFound:=paired_original_fetch paired1.heap paired1.included paired1.atoms state1 found
  have actualCell : actual1.data.heap (tau index)=some (.atom offset,mapPtr tau cellTail) :=
    paired_original_fetch paired1.heap paired1.included paired1.atoms state1 cellFound
  have failure:=raw_apply_print_cell_host_limit_failure env bounds b printer bindings actual1 names
    (mapPtr tau values) (mapPtr tau environment) (tau index) offset (mapPtr tau cellTail) (mapPtr tau tail) actualCell actualFound printed byte tailName spelling event
    (fuel-cost) (steps+BitVec.ofNat 32 cost) pending1 hits1 s1 m1 f4 w1 dynamic1 state1 rfl
    (by omega) noMutations
    (by simp only [mappedDifferent,ite_false,Nat.add_zero,output];split at outputRoom <;> omega)
    (by simp only [mappedDifferent,ite_false,Nat.add_zero,events];omega)
    (by simpa only [printMarkerWorld,mappedDifferent,ite_false,output] using outputRoom)
    (by simpa only [printMarkerWorld,mappedDifferent,ite_false,events] using eventRoom)
    (by
      cases event <;> simp only [Bool.false_eq_true,ite_false,ite_true] at full ⊢
      · rw [(PrintEffects.name _ _).output_length] at full
        rw [(PrintEffects.name _ _).output_length]
        simpa only [printMarkerWorld,mappedDifferent,ite_false,hitWorld,characterWorld,output] using full
      · rw [(PrintEffects.name _ _).events_length] at full
        rw [(PrintEffects.name _ _).events_length]
        simpa only [printMarkerWorld,mappedDifferent,ite_false,hitWorld,characterWorld,events] using full)
  have environmentSaved:=saved_pair_pointer saved1 oldEnvironment
  simp only [environmentSaved] at failure
  obtain ⟨_,saveValues,_⟩:=browser_run_of_reduceTrans
    (RepairedReader.application_apply_arguments env s1 (.atom 28) (mapPtr sigma arguments) (mapPtr sigma environment)
      (mapPtr tau values) st.data.next) b w1
  have firstBody:=browser_run_trans (browser_run_append firstRun (toEList RepairedReader.applicationAfterEvlis)) saveValues
  have wrapped:=((((failure.append rest).before firstBody).label 1 []).native caller 1).before entryRun
  have finalState:=state1.afterApplyPrintPrefix printer bindings (used:=printed.length+4) (by omega)
  have faultStore : (nameHostFault event
      (printPrefixStore printer.toPrintRuntime (scanTickStore env.toScanRuntime s1 (fuel-cost) (steps+BitVec.ofNat 32 cost))
        (fuel-cost-1) (steps+BitVec.ofNat 32 cost+1) (printed.length+4))
      (nameWorld (hitWorld (characterWorld (printMarkerWorld (hitWorld w1 17) (mapPtr tau values)) (extendedByte 40)) 34) printed) byte).store=
      printPrefixStore printer.toPrintRuntime (scanTickStore env.toScanRuntime s1 (fuel-cost) (steps+BitVec.ofNat 32 cost))
        (fuel-cost-1) (steps+BitVec.ofNat 32 cost+1) (printed.length+4) := by
    cases event <;> rfl
  refine ⟨actual1,tau,s1,m1,w1,pending1,hits1,dynamic1,paired1,saved1,state1,heap1,atoms1,growth1,actualFirst,?_,?_,?_⟩
  · rw [paired1.world];exact input1
  · rw [faultStore];exact finalState
  · exact wrapped

/-- Genuine original cell-valued QUOTE/NIL Evlis and alloc12 build the value list before the
full application20/Apply19/PRINT28 host fault. Neither child IH nor future failure
is an input. Arbitrary earlier I/O, original heap/name scope and pending collector
contexts survive; initialized reachability and other failures remain separate. -/
theorem paired_precise_application_quote_print_cell_host_limit_failure
    (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (printer : ListRuntime) (bindings : RepairedReader.EvaluatorPrintBindings env printer)
    (names : SourceNames) (effects : AssemblyLisp.PrimitiveEffects) (st : AssemblyLisp.EvalState)
    (arguments environment quoted rest cellTail : Ptr) (quoteIndex index offset : Nat)
    (cellFound : st.data.heap index=some (.atom offset,cellTail)) (ceiling : EvaluationCeiling)
    (different : arguments≠.atom 0)
    (found : AssemblyLisp.fetch st arguments=some (.cell quoteIndex,.atom 0))
    (quote : AssemblyLisp.fetch st (.cell quoteIndex)=some (.atom 12,quoted))
    (selected : AssemblyLisp.fetch st quoted=some (.cell index,rest))
    (oldEnvironment : OldPtr st.data.next environment) (oldValue : OldPtr st.data.next (.cell index)) (allocationBound : st.data.next+1≤ceiling.heap)
    (printed : List X86.Byte) (byte : X86.Byte) (tailName : List X86.Byte)
    (spelling : names.spelling offset=some (printed++byte::tailName)) (event : Bool)
    (actual : AssemblyLisp.EvalState) (sigma : Nat → Nat) (fuel : Nat) (steps pending hits : I32)
    (s : StoreRecord) (m : Memory) (caller : Frame) (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (paired : PairedEvaluationState st actual sigma names)
    (inputs : RawRecordExactEvaluationInputs env bounds actual [] 4 ceiling names
      fuel steps pending hits s caller m w dynamic)
    (enough : 4+printed.length+5≤fuel)
    (outputRoom : w.output.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+
      (AssemblyPrinter.nameRequests browserPrintContext printed).length+
      (if event then 1 else 0)≤262144)
    (eventRoom : w.events.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+
      (AssemblyPrinter.nameRequests browserPrintContext printed).length≤524288)
    (full : if event then 524288≤(nameWorld (hitWorld (characterWorld w (extendedByte 40)) 34) printed).events.length
      else 262144≤(nameWorld (hitWorld (characterWorld w (extendedByte 40)) 34) printed).output.length) :
    PairedApplicationPrintCellHostFaultResult env bounds b printer st (AssemblyLisp.alloc st (.cell index) (.atom 0))
      sigma names arguments environment (.cell st.data.next) printed byte event 4 fuel ceiling steps s caller m w := by
  have valueList : AssemblyLisp.fetch (AssemblyLisp.alloc st (.cell index) (.atom 0)) (.cell st.data.next)=
      some (.cell index,.atom 0) := by simp [AssemblyLisp.fetch,AssemblyLisp.alloc,Lisp.alloc,write]
  have existing : AssemblyLisp.fetch (AssemblyLisp.alloc st (.cell index) (.atom 0)) (.cell index)=
      some (.atom offset,cellTail) := by
    have differentIndex : index≠st.data.next := by change index<st.data.next at oldValue;omega
    simpa only [AssemblyLisp.fetch,AssemblyLisp.alloc,Lisp.alloc,write,ite_eq_right differentIndex] using cellFound
  exact paired_precise_application_print_cell_host_limit_failure env bounds b printer bindings names names st
    (AssemblyLisp.alloc st (.cell index) (.atom 0)) arguments environment (.cell st.data.next) index offset cellTail (.atom 0) existing 4 ceiling
    oldEnvironment (by intro impossible;cases impossible) valueList
    (paired_precise_evlis_single_quote env bounds b names effects st arguments environment quoted (.cell index) rest quoteIndex
      ceiling different found quote selected oldEnvironment oldValue allocationBound)
    printed byte tailName spelling event actual sigma fuel steps pending hits s m caller w dynamic paired inputs enough
    outputRoom eventRoom full

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_application_print_cell_host_limit_failure
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_application_quote_print_cell_host_limit_failure
