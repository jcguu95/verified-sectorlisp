import SectorLispWasm.RepairedApplyPrintHostFailure
import SectorLispWasm.ObjectCellHostFailure

namespace SectorLisp.WasmBridge
open Wasm IrisWasm SlispCompiler.Wasm

/-- Complete actual PRINT28 branch constructs hit17/register packing/NIL-or-CR,
then cell object34/list35/atomic head object34/any successful name prefix and a concrete output/event failure.
The decoder/return suffix remains pending. No supplied child failure or future run;
initial representation/name/memory/capacity/no-mutation duties explicit. -/
theorem apply_print_body_cell_host_limit_failure (env : RepairedReader.EvaluatorRuntime) (printer : ListRuntime)
    (b : HostBindings) (bindings : RepairedReader.EvaluatorPrintBindings env printer)
    (semantic : AssemblyLisp.EvalState) (m : Memory) (memory : RepairedReader.EvalMemory semantic m)
    (arguments environment : Ptr) (index offset : Nat) (cellTail : Ptr)
    (cellFound : semantic.data.heap index=some (.atom offset,cellTail))
    (printed : List X86.Byte) (byte : X86.Byte) (tailName : List X86.Byte) (event : Bool)
    (fuel finish : Nat) (steps cache pending scratch hits : I32) (s : StoreRecord) (f : Frame) (w : HostWorld)
    (state : RepairedReader.EvaluatorState env semantic.data.next fuel finish steps cache pending scratch hits s m)
    (instanceEq : f.inst=env.inst) (encoded : Encodable arguments)
    (savedArguments : f.locs[1]?=some (.int32 (runtimeWord arguments)))
    (savedFirst : f.locs[6]?=some (.int32 (runtimeWord (.cell index))))
    (savedEnvironment : f.locs[2]?=some (.int32 (runtimeWord environment))) (locals : 9<f.locs.length)
    (stored : NameStored m offset (printed++byte::tailName)) (nonzero : ∀ ch∈printed++[byte],ch≠0)
    (atom : offset+printed.length<32768) (capacity : offset+printed.length+1≤lengthMem m)
    (enough : printed.length+4≤fuel) (noMutations : w.mutations=[])
    (markerOutput : w.output.length+(if arguments=.atom 0 then (characterBytes (extendedByte 13)).length else 0)≤262144)
    (markerEvents : w.events.length+(if arguments=.atom 0 then (characterBytes (extendedByte 13)).length else 0)≤524288)
    (outputRoom : (printMarkerWorld w arguments).output.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+
      (AssemblyPrinter.nameRequests browserPrintContext printed).length+
      (if event then 1 else 0)≤262144)
    (eventRoom : (printMarkerWorld w arguments).events.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+
      (AssemblyPrinter.nameRequests browserPrintContext printed).length≤524288)
    (full : if event then 524288≤(nameWorld (hitWorld (characterWorld (printMarkerWorld w arguments) (extendedByte 40)) 34) printed).events.length
      else 262144≤(nameWorld (hitWorld (characterWorld (printMarkerWorld w arguments) (extendedByte 40)) 34) printed).output.length) :
    BrowserFailedExecution b ⟨s,f,toEList EvalCallBody.print,w⟩
      (nameHostFault event (printPrefixStore printer.toPrintRuntime s fuel steps (printed.length+4))
        (nameWorld (hitWorld (characterWorld (printMarkerWorld (hitWorld w 17) arguments) (extendedByte 40)) 34) printed) byte) := by
  let initial : AssemblyPrinter.PrintRegisters:=⟨28,X86.encodePtr environment⟩
  let f9:=setLocalFrame f 9 (.int32 (registerWord initial))
  let w1:=hitWorld w 17
  let afterOutput : List AdministrativeInstruction:=[const32 65535,.basic (.binop .i32 (.i .and)),.basic (.call 8),.basic .return_]
  obtain ⟨hitActions,hit⟩:=browser_hit_call b s f w env.hitAddress 17
    (by rw [instanceEq];exact env.hitBinding) (by rw [state.funcs];exact env.hitClosure)
  obtain ⟨initActions,initRun,_⟩:=browser_run_of_reduceTrans (apply_print_local_init s f environment savedEnvironment locals) b w1
  have arguments9 : f9.locs[1]?=some (.int32 (runtimeWord arguments)) := by rw [setLocalFrame_other f 9 1 _ (by decide)];exact savedArguments
  have first9 : f9.locs[6]?=some (.int32 (runtimeWord (.cell index))) := by rw [setLocalFrame_other f 9 6 _ (by decide)];exact savedFirst
  have registers9 : f9.locs[9]?=some (.int32 (registerWord initial)) := by simp [f9,setLocalFrame,locals]
  have instance9 : f9.inst=printer.inst := instanceEq.trans bindings.instEq.symm
  have locals9 : 9<f9.locs.length := by simpa only [f9,setLocalFrame,List.length_set] using locals
  have funcs : s.funcs=printer.funcs := (state.toPrinter bindings).funcs
  obtain ⟨outputActions,f',output,instance'⟩:=apply_print_arguments_host_prefix printer b s f9 arguments (.cell index) initial w1
    instance9 funcs encoded arguments9 first9 registers9 locals9 noMutations
    (by simpa [w1,hitWorld] using markerOutput) (by simpa [w1,hitWorld] using markerEvents)
  have initOutput:=browser_run_trans (browser_run_append initRun (toEList applyPrintOutput)) output
  have hitOutput:=browser_run_trans (browser_run_append hit (toEList (applyPrintInit++applyPrintOutput))) initOutput
  have before : BrowserRun b (hitActions++(initActions++outputActions))
      ⟨s,f,toEList ([.const (.int32 17),.call 3]++applyPrintInit++applyPrintOutput),w⟩
      ⟨s,f',objectPrintCode (.cell index) (printMarkerRegisters initial arguments),printMarkerWorld w1 arguments⟩ := by
    simpa only [toEList,List.map_append,List.map_cons,List.map_nil,const32,appendBrowserConfig,List.nil_append,
      List.append_assoc,f9,initial,w1] using hitOutput
  have noMutations1 : (printMarkerWorld w1 arguments).mutations=[] := by
    unfold printMarkerWorld;split <;> simpa [w1,characterWorld,hitWorld] using noMutations
  have out1 : (printMarkerWorld w1 arguments).output.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+
      (AssemblyPrinter.nameRequests browserPrintContext printed).length+
      (if event then 1 else 0)≤262144 := by
    by_cases empty : arguments=.atom 0 <;> simpa [printMarkerWorld,empty,w1,characterWorld,hitWorld] using outputRoom
  have events1 : (printMarkerWorld w1 arguments).events.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+
      (AssemblyPrinter.nameRequests browserPrintContext printed).length≤524288 := by
    by_cases empty : arguments=.atom 0 <;> simpa [printMarkerWorld,empty,w1,characterWorld,hitWorld] using eventRoom
  have full1 : if event then 524288≤(nameWorld (hitWorld (characterWorld (printMarkerWorld w1 arguments) (extendedByte 40)) 34) printed).events.length
      else 262144≤(nameWorld (hitWorld (characterWorld (printMarkerWorld w1 arguments) (extendedByte 40)) 34) printed).output.length := by
    obtain ⟨out,ev,_,_,_⟩:=name_world_observations (hitWorld (characterWorld (printMarkerWorld w arguments) (extendedByte 40)) 34) printed
    obtain ⟨out1,ev1,_,_,_⟩:=name_world_observations (hitWorld (characterWorld (printMarkerWorld w1 arguments) (extendedByte 40)) 34) printed
    rw [out,ev] at full;rw [out1,ev1]
    by_cases empty : arguments=.atom 0 <;> simpa [printMarkerWorld,empty,w1,characterWorld,hitWorld] using full
  have allocated:=memory.domain index (.atom offset) cellTail cellFound
  have failed:=object_cell_atom_head_host_limit_failure printer b s f' m semantic.data.heap
    index semantic.data.next fuel steps offset cellTail (printMarkerRegisters initial arguments)
    printed byte tailName (printMarkerWorld w1 arguments) event
    (state.toPrinter bindings) instance' memory.stored cellFound allocated
    (memory.width index allocated) (memory.address index allocated) (memory.capacity index allocated)
    stored nonzero atom capacity enough noMutations1 out1 events1 full1
  have whole:=(failed.append afterOutput).before (browser_run_append before afterOutput)
  simpa only [apply_print_local_split,applyPrintOutput,applyPrintFinish,toEList,List.map_append,List.map_cons,List.map_nil,
    List.append_assoc,List.cons_append,List.nil_append,appendBrowserConfig,afterOutput,const32,w1] using whole

/-- Complete actual Apply19 dispatch/tick/both field reads enters PRINT28,
then constructs BOTH marker cases and the arbitrary name-prefix host exception.
Every Apply/PRINT/cell/list/atom/name/decoder/return context remains pending. Only initial
state/heap fetch/name/memory/capacity/no mutations are supplied; no child failure
or future run. This does not assert all initialized host/failure correctness. -/
theorem apply_print_cell_host_limit_failure (env : RepairedReader.EvaluatorRuntime) (printer : ListRuntime)
    (b : HostBindings) (bindings : RepairedReader.EvaluatorPrintBindings env printer)
    (semantic : AssemblyLisp.EvalState) (m : Memory) (memory : RepairedReader.EvalMemory semantic m)
    (arguments environment : Ptr) (index offset : Nat) (cellTail tail : Ptr)
    (cellFound : semantic.data.heap index=some (.atom offset,cellTail))
    (found : AssemblyLisp.fetch semantic arguments=some (.cell index,tail))
    (printed : List X86.Byte) (byte : X86.Byte) (tailName : List X86.Byte) (event : Bool)
    (fuel finish : Nat) (steps cache pending scratch hits : I32) (s : StoreRecord) (caller : Frame) (w : HostWorld)
    (state : RepairedReader.EvaluatorState env semantic.data.next fuel finish steps cache pending scratch hits s m)
    (instanceEq : caller.inst=env.inst)
    (stored : NameStored m offset (printed++byte::tailName)) (nonzero : ∀ ch∈printed++[byte],ch≠0)
    (atom : offset+printed.length<32768) (capacity : offset+printed.length+1≤lengthMem m)
    (enough : printed.length+5≤fuel) (noMutations : w.mutations=[])
    (markerOutput : w.output.length+(if arguments=.atom 0 then (characterBytes (extendedByte 13)).length else 0)≤262144)
    (markerEvents : w.events.length+(if arguments=.atom 0 then (characterBytes (extendedByte 13)).length else 0)≤524288)
    (outputRoom : (printMarkerWorld w arguments).output.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+
      (AssemblyPrinter.nameRequests browserPrintContext printed).length+
      (if event then 1 else 0)≤262144)
    (eventRoom : (printMarkerWorld w arguments).events.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+
      (AssemblyPrinter.nameRequests browserPrintContext printed).length≤524288)
    (full : if event then 524288≤(nameWorld (hitWorld (characterWorld (printMarkerWorld w arguments) (extendedByte 40)) 34) printed).events.length
      else 262144≤(nameWorld (hitWorld (characterWorld (printMarkerWorld w arguments) (extendedByte 40)) 34) printed).output.length) :
    BrowserFailedExecution b ⟨s,caller,RepairedReader.applyCall (.atom 28) arguments environment caller,w⟩
      (nameHostFault event
        (printPrefixStore printer.toPrintRuntime (scanTickStore env.toScanRuntime s fuel steps)
          (fuel-1) (steps+1) (printed.length+4))
        (nameWorld (hitWorld (characterWorld (printMarkerWorld (hitWorld w 17) arguments) (extendedByte 40)) 34) printed) byte) := by
  let s1:=scanTickStore env.toScanRuntime s fuel steps
  let f:=setLocalFrame (setLocalFrame (applyPrintEntryFrame env.inst arguments environment) 6
    (.int32 (runtimeWord (.cell index)))) 7 (.int32 (runtimeWord tail))
  let rest:=toEList applyAfterPrint
  have positive : 0<fuel := by omega
  obtain ⟨entryActions,entry⟩:=RepairedReader.apply_print_call_prefix env semantic fuel finish steps cache pending scratch hits
    s m caller b w arguments environment (.cell index) tail state memory positive instanceEq found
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
  have savedFirst : f.locs[6]?=some (.int32 (runtimeWord (.cell index))) := by simp [f,setLocalFrame,applyPrintEntryFrame,nZeros]
  have locals : 9<f.locs.length := by simp [f,setLocalFrame,applyPrintEntryFrame,nZeros]
  have body:=apply_print_body_cell_host_limit_failure env printer b bindings semantic m memory arguments environment index offset cellTail cellFound
    printed byte tailName event (fuel-1) finish (steps+1) cache pending scratch hits s1 f w
    (state.afterTick positive) rfl (memory.fetch_encoded found).1 savedArguments savedFirst savedEnvironment locals
    stored nonzero atom capacity (by omega) noMutations markerOutput markerEvents outputRoom eventRoom full
  have wrapped:=((((body.label 0 []).append rest).label 1 []).native caller 1)
  have whole:=wrapped.before (BrowserRun.tail entry (.internal enter))
  simpa only [RepairedReader.applyCall,RepairedReader.evaluationCall,vToEList,List.map_cons,List.map_nil,
    runtimeWord,SlispCompiler.pointerWord,const32,s1,show BitVec.ofNat 32 28=(28:I32) from rfl] using whole


end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.apply_print_body_cell_host_limit_failure
#print axioms SectorLisp.WasmBridge.apply_print_cell_host_limit_failure
