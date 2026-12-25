import SectorLispWasm.RepairedPrintResultWidth
import SectorLispWasm.RepairedRecordPrint
import SectorLispWasm.RepairedRecordEvaluationSimulation
import SectorLispWasm.RepairedRecordNamedSourceCost
import SectorLispWasm.ApplyPrintLocal
import SectorLispWasm.RepairedNamedPrimitiveSource

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/- Exact existing PRINT instructions with a result-width duty instead of a bound
on the whole heap. No canonical source result or successful run is assumed.
Full raw/failure and source certificate existence remain open. -/
/-- The complete actual PRINT branch body, including hit17, local register packing,
NIL/CR selection, all native object/list recursion, low16/decode8 and explicit return.
Every child run is constructed from the original finite source certificate. -/
theorem apply_print_body_result_bounded (env : EvaluatorRuntime) (printer : ListRuntime)
    (b : HostBindings) (bindings : EvaluatorPrintBindings env printer)
    (semantic out : AssemblyLisp.EvalState) (names : X86.SymbolNames) (m : Memory)
    (memory : EvalMemory semantic m) (printMemory : PrintMemory semantic names m)
    (arguments first environment result : Ptr) (events : List X86.BiosEvent) (cost : Nat)
    (source : PrintBuiltinCost browserPrintContext names semantic arguments first environment out result events cost)
    (encoded : Encodable arguments) (fuel finish : Nat) (steps cache pending scratch hits : I32)
    (s : StoreRecord) (f : Frame) (w : HostWorld)
    (state : EvaluatorState env semantic.data.next fuel finish steps cache pending scratch hits s m)
    (instanceEq : f.inst=env.inst) (savedArguments : f.locs[1]?=some (.int32 (runtimeWord arguments)))
    (savedFirst : f.locs[6]?=some (.int32 (runtimeWord first)))
    (savedEnvironment : f.locs[2]?=some (.int32 (runtimeWord environment))) (locals : 9<f.locs.length)
    (enough : cost≤fuel) (fits : PrintResultFits result) (noMutations : w.mutations=[])
    (outputRoom : w.output.length+events.length≤262144) (eventRoom : w.events.length+events.length≤524288) :
    ∃ actions s' f' w', BrowserRun b actions ⟨s,f,toEList EvalCallBody.print,w⟩
      ⟨s',f',[const32 (runtimeWord result),.basic .return_],w'⟩ ∧ f'.inst=env.inst ∧
      EvaluatorState env out.data.next (fuel-cost) finish (steps+BitVec.ofNat 32 cost)
        cache pending scratch hits s' m ∧ EvalMemory out m ∧ EvaluationEffects w w' events ∧ PrintStoreFrame s s' := by
  obtain ⟨registers,requests,child,resultEq,valid,outEq,eventEq⟩:=source
  subst out; subst events
  simp only [List.length_map] at outputRoom eventRoom
  let initial : AssemblyPrinter.PrintRegisters:=⟨28,X86.encodePtr environment⟩
  let f9:=setLocalFrame f 9 (.int32 (registerWord initial))
  let w1:=hitWorld w 17
  let afterOutput : List AdministrativeInstruction:=[const32 65535,.basic (.binop .i32 (.i .and)),.basic (.call 8),.basic .return_]
  obtain ⟨hitActions,hit⟩:=browser_hit_call b s f w env.hitAddress 17
    (by rw [instanceEq]; exact env.hitBinding) (by rw [state.funcs]; exact env.hitClosure)
  have initialized:=apply_print_local_init s f environment savedEnvironment locals
  obtain ⟨initActions,initRun,_⟩:=browser_run_of_reduceTrans initialized b w1
  have savedArguments9 : f9.locs[1]?=some (.int32 (runtimeWord arguments)) := by
    rw [setLocalFrame_other f 9 1 _ (by decide)]; exact savedArguments
  have savedFirst9 : f9.locs[6]?=some (.int32 (runtimeWord first)) := by
    rw [setLocalFrame_other f 9 6 _ (by decide)]; exact savedFirst
  have savedRegisters9 : f9.locs[9]?=some (.int32 (registerWord initial)) :=
    by simp [f9,setLocalFrame,locals]
  have instance9 : f9.inst=printer.inst := instanceEq.trans bindings.instEq.symm
  have locals9 : 9<f9.locs.length := by simpa only [f9,setLocalFrame,List.length_set] using locals
  obtain ⟨childActions,s',f',w',run,instance',printed,effects,frame⟩:=apply_print_local_arguments printer b
    semantic names m printMemory arguments first initial registers requests cost child encoded
    fuel steps s f9 w1 (state.toPrinter bindings) instance9 savedArguments9 savedFirst9 savedRegisters9 locals9
    enough (by simpa only [w1,hitWorld] using noMutations)
    (by simpa only [w1,hitWorld] using outputRoom) (by simpa only [w1,hitWorld] using eventRoom)
  have initThenOutput:=browser_run_trans (browser_run_append initRun (toEList applyPrintOutput)) run
  have hitThenOutput:=browser_run_trans
    (browser_run_append hit (toEList (applyPrintInit++applyPrintOutput))) initThenOutput
  have bodyPrefix : BrowserRun b (hitActions++(initActions++childActions))
      ⟨s,f,toEList ([.const (.int32 17),.call 3]++applyPrintInit++applyPrintOutput),w⟩
      ⟨s',f',[const32 (registerWord registers)],w'⟩ := by
    simpa only [toEList,List.map_append,List.map_cons,List.map_nil,const32,appendBrowserConfig,List.nil_append,List.append_assoc,f9,initial,w1] using hitThenOutput
  have returned:=print_result_decode_bounded printer s' f' registers semantic.data.next result
    instance' printed.funcs resultEq valid fits
  obtain ⟨decodeActions,decodeRun,_⟩:=browser_run_of_reduceTrans returned b w'
  have completed:=browser_run_trans (browser_run_append bodyPrefix afterOutput)
    (browser_run_append decodeRun [.basic .return_])
  have whole : BrowserRun b ((hitActions++(initActions++childActions))++decodeActions)
      ⟨s,f,toEList EvalCallBody.print,w⟩
      ⟨s',f',[const32 (runtimeWord result),.basic .return_],w'⟩ := by
    simpa only [apply_print_local_split,applyPrintOutput,applyPrintFinish,toEList,List.map_append,
      List.map_cons,List.map_nil,List.append_assoc,List.cons_append,List.nil_append,appendBrowserConfig,afterOutput,const32] using completed
  have observations:=(EvaluationEffects.hit w 17).trans (EvaluationEffects.ofPrint effects)
  exact ⟨_,s',f',w',whole,instance'.trans bindings.instEq,state.afterPrint bindings printed frame,
    memory.afterPrint requests,by simpa only [List.nil_append,w1] using observations,frame⟩


/-- Complete native Apply19 PRINT28 from invocation to the ORIGINAL caller. Actual
entry/tick, all preceding dispatch checks, both field calls, local CR/object execution,
mask/decoder and both return labels are constructed. Original finite PRINT supplies
all recursive children; no future execution or post-state is assumed. -/
theorem apply_print_result_bounded (env : EvaluatorRuntime) (printer : ListRuntime)
    (b : HostBindings) (bindings : EvaluatorPrintBindings env printer)
    (semantic out : AssemblyLisp.EvalState) (names : X86.SymbolNames) (m : Memory)
    (memory : EvalMemory semantic m) (printMemory : PrintMemory semantic names m)
    (arguments first tail environment result : Ptr) (events : List X86.BiosEvent) (cost : Nat)
    (found : AssemblyLisp.fetch semantic arguments=some (first,tail))
    (source : PrintBuiltinCost browserPrintContext names semantic arguments first environment out result events cost)
    (fuel finish : Nat) (steps cache pending scratch hits : I32) (s : StoreRecord) (caller : Frame) (w : HostWorld)
    (state : EvaluatorState env semantic.data.next fuel finish steps cache pending scratch hits s m)
    (instanceEq : caller.inst=env.inst) (enough : cost+1≤fuel) (fits : PrintResultFits result)
    (noMutations : w.mutations=[]) (outputRoom : w.output.length+events.length≤262144)
    (eventRoom : w.events.length+events.length≤524288) :
    ∃ actions s' w', BrowserRun b actions
      ⟨s,caller,[const32 28,const32 (runtimeWord arguments),const32 (runtimeWord environment),.basic (.call 19)],w⟩
      ⟨s',caller,[const32 (runtimeWord result)],w'⟩ ∧
      EvaluatorState env out.data.next (fuel-(cost+1)) finish (steps+BitVec.ofNat 32 (cost+1))
        cache pending scratch hits s' m ∧ EvalMemory out m ∧ EvaluationEffects w w' events ∧ PrintStoreFrame s s' := by
  let s1:=scanTickStore env.toScanRuntime s fuel steps
  let f:=setLocalFrame (setLocalFrame (applyPrintEntryFrame env.inst arguments environment) 6
    (.int32 (runtimeWord first))) 7 (.int32 (runtimeWord tail))
  let rest:=toEList applyAfterPrint
  have positive : 0<fuel := by omega
  obtain ⟨entryActions,entry⟩:=apply_print_call_prefix env semantic fuel finish steps cache pending scratch hits
    s m caller b w arguments environment first tail state memory positive instanceEq found
  have enter : ReduceTuple
      (s1,caller,[.local 1 f [.label 1 [] ([.basic (.block (.result none) EvalCallBody.print)]++rest)]])
      (s1,caller,[.local 1 f [.label 1 [] ([.label 0 [] (toEList EvalCallBody.print)]++rest)]]) :=
    Reduce.local (reduce_label_context (reduce_append
      (Reduce.block (tn:=[]) (tm:=[]) (vs:=[]) rfl rfl rfl) rest) 1)
  have savedArguments : f.locs[1]?=some (.int32 (runtimeWord arguments)) := by
    simp only [f,setLocalFrame_other _ 7 1 _ (by decide),setLocalFrame_other _ 6 1 _ (by decide)]
    simp [applyPrintEntryFrame]
  have savedEnvironment : f.locs[2]?=some (.int32 (runtimeWord environment)) := by
    simp only [f,setLocalFrame_other _ 7 2 _ (by decide),setLocalFrame_other _ 6 2 _ (by decide)]
    simp [applyPrintEntryFrame]
  have savedFirst : f.locs[6]?=some (.int32 (runtimeWord first)) := by
    simp [f,setLocalFrame,applyPrintEntryFrame,nZeros]
  have locals : 9<f.locs.length := by simp [f,setLocalFrame,applyPrintEntryFrame,nZeros]
  obtain ⟨bodyActions,s',f',w',body,instance',final,represented,effects,frame⟩:=apply_print_body_result_bounded
    env printer b bindings semantic out names m memory printMemory arguments first environment result events cost source
    (memory.fetch_encoded found).1 (fuel-1) finish (steps+1) cache pending scratch hits s1 f w
    (state.afterTick positive) rfl savedArguments savedFirst savedEnvironment locals (by omega) fits
    noMutations outputRoom eventRoom
  have wrapped:=browser_run_native (browser_run_label
    (browser_run_append (browser_run_label body 0 []) rest) 1 []) caller 1
  have completed:=BrowserRun.tail
    (browser_run_trans (BrowserRun.tail entry (.internal enter)) wrapped)
    (.internal (copy_atom_return s' caller f' (runtimeWord result) rest))
  have fuelEq : fuel-1-cost=fuel-(cost+1) := by omega
  have stepsEq : steps+1+BitVec.ofNat 32 cost=steps+BitVec.ofNat 32 (cost+1) := by
    rw [BitVec.add_assoc,show (1:I32)=BitVec.ofNat 32 1 from rfl,←BitVec.ofNat_add]
    congr 2; omega
  rw [fuelEq,stepsEq] at final
  have tickFrame : PrintStoreFrame s s1 := by
    refine ⟨?_,rfl⟩
    intro index differentFuel differentSteps
    unfold s1 scanTickStore tickStore
    rw [global_write_other _ _ _ _ _ differentSteps.symm,global_write_other _ _ _ _ _ differentFuel.symm]
  exact ⟨_,s',w',completed,final,represented,effects,tickFrame.trans frame⟩


/-- Complete actual PRINT Apply19/PRINT28 preserves record-coherent state and
ordered I/O. All existing finite host/layout bounds remain explicit. -/
theorem record_apply_print_result_bounded (env : EvaluatorRuntime) (bounds : ScanBounds)
    (b : HostBindings) (printer : ListRuntime) (bindings : EvaluatorPrintBindings env printer)
    (st out : AssemblyLisp.EvalState) (names : SourceNames)
    (arguments first tail environment result : Ptr) (events : List X86.BiosEvent) (cost : Nat)
    (source : PrintBuiltinCost browserPrintContext names.spelling st arguments first environment out result events cost)
    (found : AssemblyLisp.fetch st arguments=some (first,tail))
    (fuel : Nat) (steps pending hits : I32) (s : StoreRecord) (m : Memory) (caller : Frame)
    (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (state : RecordEvaluationState env bounds st names fuel steps pending hits s m dynamic)
    (instanceEq : caller.inst=env.inst) (enough : cost+1≤fuel) (fits : PrintResultFits result)
    (noMutations : w.mutations=[]) (outputRoom : w.output.length+events.length≤262144)
    (eventRoom : w.events.length+events.length≤524288) :
    ∃ actions s' w', BrowserRun b actions
      ⟨s,caller,applyCall (.atom 28) arguments environment caller,w⟩
      ⟨s',caller,[const32 (runtimeWord result)],w'⟩ ∧
      RecordEvaluationState env bounds out names (fuel-(cost+1))
        (steps+BitVec.ofNat 32 (cost+1)) pending hits s' m dynamic ∧
      Encodable result ∧ EvaluationEffects w w' events := by
  have originalSource:=source
  obtain ⟨registers,requests,child,resultEq,valid,outEq,eventEq⟩:=source
  obtain ⟨actions,s',w',run,post,memory,effects,frame⟩:=
    apply_print_result_bounded env printer b bindings st out names.spelling m state.memory state.printMemory
      arguments first tail environment result events cost found originalSource fuel names.finish steps
      (BitVec.ofNat 32 st.cache.toNat) pending (BitVec.ofNat 32 bounds.scratch) hits s caller w
      state.runtime instanceEq enough fits noMutations outputRoom eventRoom
  have cacheEq : out.cache=st.cache := by rw [outEq];rfl
  have final : RecordEvaluationState env bounds out names (fuel-(cost+1))
      (steps+BitVec.ofNat 32 (cost+1)) pending hits s' m dynamic := by
    refine ⟨?_,memory,?_,state.pages,state.records,?_⟩
    · simpa only [cacheEq] using post
    · simpa only [outEq,AssemblyPrinter.printedState] using state.nameMemory
    · simpa only [outEq,AssemblyPrinter.printedState] using state.fields
  have encoded : Encodable result := by
    cases result with
    | atom atom => exact valid
    | cell index => exact state.memory.width index valid
  exact ⟨actions,s',w',run,final,encoded,effects⟩
/-- Current record bytes supply PRINT names; the complete Apply19 call returns
the same recursive contract. Only the actual returned pointer must fit the original AX encoding. -/
theorem record_named_source_print_result_bounded (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (printer : ListRuntime) (bindings : EvaluatorPrintBindings env printer)
    {metadata : PrimitiveSourceMetadata} {st out : AssemblyLisp.EvalState} {before after : SourceNames}
    {arguments first tail environment result : Ptr} {events : List X86.BiosEvent} {cost symbol : Nat}
    (source : RecordNamedPrintCost metadata st arguments first environment out result events cost before after)
    (kind : AssemblyLisp.builtinKind symbol=.print) (found : AssemblyLisp.fetch st arguments=some (first,tail))
    (ceiling : EvaluationCeiling) (fuel : Nat) (steps pending hits : I32) (s : StoreRecord) (m : Memory)
    (caller : Frame) (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (inputs : RecordEvaluationInputs env bounds st events (cost+1) ceiling before fuel steps pending hits s caller m w dynamic)
    (fits : PrintResultFits result) :
    RecordEvaluationResult env bounds b out after result events (cost+1) ceiling
      (applyCall (.atom symbol) arguments environment caller) fuel steps s caller m w := by
  have same:=builtin_print_symbol kind
  subst symbol
  obtain ⟨same,spelling,print⟩:=source
  subst after
  have enough : cost+1≤fuel := by have budget:=inputs.enough;omega
  have outputRoom : w.output.length+events.length≤262144 := by
    obtain ⟨registers,requests,child,resultEq,valid,outEq,eventEq⟩:=print
    have filtered : (events.filterMap biosOutput).length=events.length := by
      rw [eventEq]
      simp [List.filterMap_map,biosOutput,Function.comp_def]
    have room:=inputs.outputRoom
    rw [filtered] at room
    omega
  have eventRoom : w.events.length+events.length≤524288 := by have room:=inputs.eventRoom;omega
  obtain ⟨actions,s',w',run,state,encoded,effects⟩:=record_apply_print_result_bounded env bounds b printer bindings
    st out before arguments first tail environment result events cost print found fuel steps pending hits s m caller w dynamic
    inputs.state inputs.instanceEq enough fits inputs.noMutations outputRoom eventRoom
  obtain ⟨registers,requests,child,resultEq,valid,outEq,eventEq⟩:=print
  have heapBound : out.data.next≤ceiling.heap := by simpa only [outEq,AssemblyPrinter.printedState] using inputs.heapBound
  have keys : out.world.keys=st.world.keys := by rw [outEq];rfl
  have noInput : events.filterMap biosInput=[] := by
    rw [eventEq]
    simp [List.filterMap_map,biosInput,Function.comp_def]
  exact ⟨actions,s',m,w',pending,hits,dynamic,run,state,heapBound,inputs.atomBound,encoded,Nat.le_refl _,effects,
    effects.remainingInput inputs.input (by simp only [keys,noInput,List.nil_append])⟩

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.apply_print_body_result_bounded
#print axioms SectorLisp.WasmBridge.RepairedReader.apply_print_result_bounded
#print axioms SectorLisp.WasmBridge.RepairedReader.record_apply_print_result_bounded
#print axioms SectorLisp.WasmBridge.RepairedReader.record_named_source_print_result_bounded
