import SectorLispWasm.RepairedPairedApplicationPrintCellHostFailure
import SectorLispWasm.RepairedPairedPreciseOrdinary

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm

set_option maxHeartbeats 4000000

/-- Full paired/raw failure observation at the actual ordinary Eval22 caller.
Original heap/name state is kept separately from the faulting host world. -/
def PairedOrdinaryPrintCellHostFaultResult (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (printer : ListRuntime) (source out : AssemblyLisp.EvalState) (sigma : Nat → Nat) (names : SourceNames)
    (index : Nat) (environment values : Ptr) (printed : List X86.Byte) (byte : X86.Byte) (event : Bool)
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
    BrowserFailedExecution b ⟨s,caller,RepairedReader.evaluationCall 22 (mapPtr sigma (.cell index)) (mapPtr sigma environment) caller,w⟩ fault


/-- Actual Eval22 tick, CAR/CDR, native21 and dynamic11 increment precede the
constructed original QUOTE/NIL/alloc12 application20 and full Apply19/PRINT28
capacity fault. Both outer native callers, collector and all PRINT continuations
remain suspended. No child IH, future failure or normal return is assumed.
Initial paired/raw/source/fuel/capacity duties and no mutations stay explicit;
initialized host reachability, other failures and whole original Goal stay open. -/
theorem paired_precise_ordinary_quote_print_cell_host_limit_failure
    (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (printer : ListRuntime) (bindings : RepairedReader.EvaluatorPrintBindings env printer)
    (names : SourceNames) (effects : AssemblyLisp.PrimitiveEffects) (st : AssemblyLisp.EvalState)
    (index : Nat) (arguments environment quoted rest cellTail : Ptr) (quoteIndex valueIndex offset : Nat)
    (cellFound : st.data.heap valueIndex=some (.atom offset,cellTail)) (ceiling : EvaluationCeiling)
    (node : AssemblyLisp.fetch st (.cell index)=some (.atom 28,arguments))
    (different : arguments≠.atom 0)
    (found : AssemblyLisp.fetch st arguments=some (.cell quoteIndex,.atom 0))
    (quote : AssemblyLisp.fetch st (.cell quoteIndex)=some (.atom 12,quoted))
    (selected : AssemblyLisp.fetch st quoted=some (.cell valueIndex,rest))
    (oldEnvironment : OldPtr st.data.next environment) (oldValue : OldPtr st.data.next (.cell valueIndex)) (allocationBound : st.data.next+1≤ceiling.heap)
    (printed : List X86.Byte) (byte : X86.Byte) (tailName : List X86.Byte)
    (spelling : names.spelling offset=some (printed++byte::tailName)) (event : Bool)
    (actual : AssemblyLisp.EvalState) (sigma : Nat → Nat) (fuel : Nat) (steps pending hits : I32)
    (s : StoreRecord) (m : Memory) (caller : Frame) (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (paired : PairedEvaluationState st actual sigma names)
    (inputs : RawRecordExactEvaluationInputs env bounds actual [] 5 ceiling names
      fuel steps pending hits s caller m w dynamic)
    (enough : 5+printed.length+5≤fuel)
    (outputRoom : w.output.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+
      (AssemblyPrinter.nameRequests browserPrintContext printed).length+
      (if event then 1 else 0)≤262144)
    (eventRoom : w.events.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+
      (AssemblyPrinter.nameRequests browserPrintContext printed).length≤524288)
    (full : if event then 524288≤(nameWorld (hitWorld (characterWorld w (extendedByte 40)) 34) printed).events.length
      else 262144≤(nameWorld (hitWorld (characterWorld w (extendedByte 40)) 34) printed).output.length) :
    PairedOrdinaryPrintCellHostFaultResult env bounds b printer st (AssemblyLisp.alloc st (.cell valueIndex) (.atom 0))
      sigma names index environment (.cell st.data.next) printed byte event 5 fuel ceiling steps s caller m w := by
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
  have application:=paired_precise_application_quote_print_cell_host_limit_failure env bounds b printer bindings names effects st
    arguments environment quoted rest cellTail quoteIndex valueIndex offset cellFound ceiling different found quote selected oldEnvironment oldValue allocationBound
    printed byte tailName spelling event actual sigma (fuel-1) (steps+BitVec.ofNat 32 1) pending (hits+1)
    sDynamic m d w dynamic paired childInputs (by omega) outputRoom eventRoom full
  obtain ⟨actual1,tau,s1,m1,w1,pending1,hits1,dynamic1,paired1,saved1,state1,heap1,atoms1,growth1,effects1,input1,
    finalState,failed⟩:=application
  have body:=((((failed.label 1 []).native ready 1).before applicationEntry).before cellRun)
  have wrapped:=((body.label 1 []).native caller 1).before entryRun
  have fuelEq : fuel-1-4=fuel-5 := by omega
  have stepsEq : steps+BitVec.ofNat 32 1+BitVec.ofNat 32 4=steps+BitVec.ofNat 32 5 := by
    rw [BitVec.add_assoc,←BitVec.ofNat_add]
  rw [fuelEq,stepsEq] at state1 finalState wrapped
  exact ⟨actual1,tau,s1,m1,w1,pending1,hits1,dynamic1,paired1,saved1,state1,heap1,atoms1,growth1,effects1,input1,finalState,wrapped⟩

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_ordinary_quote_print_cell_host_limit_failure
