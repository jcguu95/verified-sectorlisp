import SectorLispWasm.ObjectRecursiveHostFailure
import SectorLispWasm.RepairedRecordPrintResult

namespace SectorLisp.WasmBridge
open Wasm IrisWasm SlispCompiler.Wasm

def printMarkerWorld (w : HostWorld) (arguments : Ptr) : HostWorld :=
  if arguments=.atom 0 then characterWorld w (extendedByte 13) else w

def printMarkerRegisters (registers : AssemblyPrinter.PrintRegisters) (arguments : Ptr) : AssemblyPrinter.PrintRegisters :=
  if arguments=.atom 0 then AssemblyPrinter.putCharacter registers 13 else registers

/-- Exact actual local marker/CR/object prefix, preserving the selected frame
and both original argument-marker cases. The object call has not yet executed. -/
theorem apply_print_arguments_host_prefix (env : ListRuntime) (b : HostBindings) (s : StoreRecord)
    (f : Frame) (arguments first : Ptr) (registers : AssemblyPrinter.PrintRegisters) (w : HostWorld)
    (instanceEq : f.inst=env.inst) (funcs : s.funcs=env.funcs) (encoded : Encodable arguments)
    (savedArguments : f.locs[1]?=some (.int32 (runtimeWord arguments)))
    (savedFirst : f.locs[6]?=some (.int32 (runtimeWord first)))
    (savedRegisters : f.locs[9]?=some (.int32 (registerWord registers))) (locals : 9<f.locs.length)
    (noMutations : w.mutations=[])
    (outputRoom : w.output.length+(if arguments=.atom 0 then (characterBytes (extendedByte 13)).length else 0)≤262144)
    (eventRoom : w.events.length+(if arguments=.atom 0 then (characterBytes (extendedByte 13)).length else 0)≤524288) :
    ∃ actions f',BrowserRun b actions ⟨s,f,toEList applyPrintOutput,w⟩
      ⟨s,f',objectPrintCode first (printMarkerRegisters registers arguments),printMarkerWorld w arguments⟩ ∧ f'.inst=env.inst := by
  by_cases empty : arguments=.atom 0
  · subst arguments
    let f9:=setLocalFrame f 9 (.int32 (registerWord (AssemblyPrinter.putCharacter registers 13)))
    obtain ⟨markerActions,marker⟩:=apply_print_marker_nil env b s f w registers
      (by simpa only [runtimeWord,SlispCompiler.pointerWord,show BitVec.ofNat 32 0=(0:I32) from rfl] using savedArguments)
      savedRegisters locals instanceEq funcs noMutations (by simpa using outputRoom) (by simpa using eventRoom)
    have first9 : f9.locs[6]?=some (.int32 (runtimeWord first)) := by
      rw [setLocalFrame_other f 9 6 _ (by decide)];exact savedFirst
    have registers9 : f9.locs[9]?=some (.int32 (registerWord (AssemblyPrinter.putCharacter registers 13))) := by simp [f9,setLocalFrame,locals]
    obtain ⟨loadActions,loaded,_⟩:=browser_run_of_reduceTrans
      (apply_print_object_load s f9 first (AssemblyPrinter.putCharacter registers 13) first9 registers9) b (characterWorld w (extendedByte 13))
    refine ⟨markerActions++loadActions,f9,?_,instanceEq⟩
    simpa only [applyPrintOutput,toEList,List.map_append,appendBrowserConfig,List.nil_append,f9,
      printMarkerWorld,printMarkerRegisters,ite_true,ite_eq_left rfl] using
      browser_run_trans (browser_run_append marker (toEList [.getLocal 6,.getLocal 9,.call 34])) loaded
  · obtain ⟨markerActions,marker,_⟩:=browser_run_of_reduceTrans
      (apply_print_marker_nonempty s f arguments savedArguments encoded empty) b w
    obtain ⟨loadActions,loaded,_⟩:=browser_run_of_reduceTrans (apply_print_object_load s f first registers savedFirst savedRegisters) b w
    refine ⟨markerActions++loadActions,f,?_,instanceEq⟩
    simpa only [applyPrintOutput,toEList,List.map_append,appendBrowserConfig,List.nil_append,
      printMarkerWorld,printMarkerRegisters,ite_eq_right empty] using
      browser_run_trans (browser_run_append marker (toEList [.getLocal 6,.getLocal 9,.call 34])) loaded

/-- Complete actual PRINT28 branch constructs hit17/register packing/NIL-or-CR,
then atom object34/any successful name prefix and a concrete output/event failure.
The decoder/return suffix remains pending. No supplied child failure or future run;
initial representation/name/memory/capacity/no-mutation duties explicit. -/
theorem apply_print_body_atom_host_limit_failure (env : RepairedReader.EvaluatorRuntime) (printer : ListRuntime)
    (b : HostBindings) (bindings : RepairedReader.EvaluatorPrintBindings env printer)
    (semantic : AssemblyLisp.EvalState) (m : Memory) (arguments environment : Ptr) (offset : Nat)
    (printed : List X86.Byte) (byte : X86.Byte) (tailName : List X86.Byte) (event : Bool)
    (fuel finish : Nat) (steps cache pending scratch hits : I32) (s : StoreRecord) (f : Frame) (w : HostWorld)
    (state : RepairedReader.EvaluatorState env semantic.data.next fuel finish steps cache pending scratch hits s m)
    (instanceEq : f.inst=env.inst) (encoded : Encodable arguments)
    (savedArguments : f.locs[1]?=some (.int32 (runtimeWord arguments)))
    (savedFirst : f.locs[6]?=some (.int32 (runtimeWord (.atom offset))))
    (savedEnvironment : f.locs[2]?=some (.int32 (runtimeWord environment))) (locals : 9<f.locs.length)
    (stored : NameStored m offset (printed++byte::tailName)) (nonzero : ∀ ch∈printed++[byte],ch≠0)
    (atom : offset+printed.length<32768) (capacity : offset+printed.length+1≤lengthMem m)
    (enough : printed.length+2≤fuel) (noMutations : w.mutations=[])
    (markerOutput : w.output.length+(if arguments=.atom 0 then (characterBytes (extendedByte 13)).length else 0)≤262144)
    (markerEvents : w.events.length+(if arguments=.atom 0 then (characterBytes (extendedByte 13)).length else 0)≤524288)
    (outputRoom : (printMarkerWorld w arguments).output.length+(AssemblyPrinter.nameRequests browserPrintContext printed).length+
      (if event then 1 else 0)≤262144)
    (eventRoom : (printMarkerWorld w arguments).events.length+(AssemblyPrinter.nameRequests browserPrintContext printed).length≤524288)
    (full : if event then 524288≤(nameWorld (hitWorld (printMarkerWorld w arguments) 34) printed).events.length
      else 262144≤(nameWorld (hitWorld (printMarkerWorld w arguments) 34) printed).output.length) :
    BrowserFailedExecution b ⟨s,f,toEList EvalCallBody.print,w⟩
      (nameHostFault event (printPrefixStore printer.toPrintRuntime s fuel steps (printed.length+2))
        (nameWorld (hitWorld (printMarkerWorld (hitWorld w 17) arguments) 34) printed) byte) := by
  let initial : AssemblyPrinter.PrintRegisters:=⟨28,X86.encodePtr environment⟩
  let f9:=setLocalFrame f 9 (.int32 (registerWord initial))
  let w1:=hitWorld w 17
  let afterOutput : List AdministrativeInstruction:=[const32 65535,.basic (.binop .i32 (.i .and)),.basic (.call 8),.basic .return_]
  obtain ⟨hitActions,hit⟩:=browser_hit_call b s f w env.hitAddress 17
    (by rw [instanceEq];exact env.hitBinding) (by rw [state.funcs];exact env.hitClosure)
  obtain ⟨initActions,initRun,_⟩:=browser_run_of_reduceTrans (apply_print_local_init s f environment savedEnvironment locals) b w1
  have arguments9 : f9.locs[1]?=some (.int32 (runtimeWord arguments)) := by rw [setLocalFrame_other f 9 1 _ (by decide)];exact savedArguments
  have first9 : f9.locs[6]?=some (.int32 (runtimeWord (.atom offset))) := by rw [setLocalFrame_other f 9 6 _ (by decide)];exact savedFirst
  have registers9 : f9.locs[9]?=some (.int32 (registerWord initial)) := by simp [f9,setLocalFrame,locals]
  have instance9 : f9.inst=printer.inst := instanceEq.trans bindings.instEq.symm
  have locals9 : 9<f9.locs.length := by simpa only [f9,setLocalFrame,List.length_set] using locals
  have funcs : s.funcs=printer.funcs := (state.toPrinter bindings).funcs
  obtain ⟨outputActions,f',output,instance'⟩:=apply_print_arguments_host_prefix printer b s f9 arguments (.atom offset) initial w1
    instance9 funcs encoded arguments9 first9 registers9 locals9 noMutations
    (by simpa [w1,hitWorld] using markerOutput) (by simpa [w1,hitWorld] using markerEvents)
  have initOutput:=browser_run_trans (browser_run_append initRun (toEList applyPrintOutput)) output
  have hitOutput:=browser_run_trans (browser_run_append hit (toEList (applyPrintInit++applyPrintOutput))) initOutput
  have before : BrowserRun b (hitActions++(initActions++outputActions))
      ⟨s,f,toEList ([.const (.int32 17),.call 3]++applyPrintInit++applyPrintOutput),w⟩
      ⟨s,f',objectPrintCode (.atom offset) (printMarkerRegisters initial arguments),printMarkerWorld w1 arguments⟩ := by
    simpa only [toEList,List.map_append,List.map_cons,List.map_nil,const32,appendBrowserConfig,List.nil_append,
      List.append_assoc,f9,initial,w1] using hitOutput
  have noMutations1 : (printMarkerWorld w1 arguments).mutations=[] := by
    unfold printMarkerWorld;split <;> simpa [w1,characterWorld,hitWorld] using noMutations
  have out1 : (printMarkerWorld w1 arguments).output.length+(AssemblyPrinter.nameRequests browserPrintContext printed).length+
      (if event then 1 else 0)≤262144 := by
    by_cases empty : arguments=.atom 0 <;> simpa [printMarkerWorld,empty,w1,characterWorld,hitWorld] using outputRoom
  have events1 : (printMarkerWorld w1 arguments).events.length+(AssemblyPrinter.nameRequests browserPrintContext printed).length≤524288 := by
    by_cases empty : arguments=.atom 0 <;> simpa [printMarkerWorld,empty,w1,characterWorld,hitWorld] using eventRoom
  have full1 : if event then 524288≤(nameWorld (hitWorld (printMarkerWorld w1 arguments) 34) printed).events.length
      else 262144≤(nameWorld (hitWorld (printMarkerWorld w1 arguments) 34) printed).output.length := by
    obtain ⟨out,ev,_,_,_⟩:=name_world_observations (hitWorld (printMarkerWorld w arguments) 34) printed
    obtain ⟨out1,ev1,_,_,_⟩:=name_world_observations (hitWorld (printMarkerWorld w1 arguments) 34) printed
    rw [out,ev] at full;rw [out1,ev1]
    by_cases empty : arguments=.atom 0 <;> simpa [printMarkerWorld,empty,w1,characterWorld,hitWorld] using full
  have failed:=object_atom_recursive_host_limit_failure printer.toObjectRuntime b s f' m fuel steps offset
    (printMarkerRegisters initial arguments) printed byte tailName (printMarkerWorld w1 arguments) event
    (state.toPrinter bindings).toPrintRuntimeState instance' stored nonzero atom capacity enough noMutations1 out1 events1 full1
  have whole:=(failed.append afterOutput).before (browser_run_append before afterOutput)
  simpa only [apply_print_local_split,applyPrintOutput,applyPrintFinish,toEList,List.map_append,List.map_cons,List.map_nil,
    List.append_assoc,List.cons_append,List.nil_append,appendBrowserConfig,afterOutput,const32,w1] using whole

/-- Complete actual Apply19 dispatch/tick/both field reads enters PRINT28,
then constructs BOTH marker cases and the arbitrary name-prefix host exception.
Every Apply/PRINT/object/name/decoder/return context remains pending. Only initial
state/heap fetch/name/memory/capacity/no mutations are supplied; no child failure
or future run. This does not assert all initialized host/failure correctness. -/
theorem apply_print_atom_host_limit_failure (env : RepairedReader.EvaluatorRuntime) (printer : ListRuntime)
    (b : HostBindings) (bindings : RepairedReader.EvaluatorPrintBindings env printer)
    (semantic : AssemblyLisp.EvalState) (m : Memory) (memory : RepairedReader.EvalMemory semantic m)
    (arguments environment : Ptr) (offset : Nat) (tail : Ptr)
    (found : AssemblyLisp.fetch semantic arguments=some (.atom offset,tail))
    (printed : List X86.Byte) (byte : X86.Byte) (tailName : List X86.Byte) (event : Bool)
    (fuel finish : Nat) (steps cache pending scratch hits : I32) (s : StoreRecord) (caller : Frame) (w : HostWorld)
    (state : RepairedReader.EvaluatorState env semantic.data.next fuel finish steps cache pending scratch hits s m)
    (instanceEq : caller.inst=env.inst)
    (stored : NameStored m offset (printed++byte::tailName)) (nonzero : ∀ ch∈printed++[byte],ch≠0)
    (atom : offset+printed.length<32768) (capacity : offset+printed.length+1≤lengthMem m)
    (enough : printed.length+3≤fuel) (noMutations : w.mutations=[])
    (markerOutput : w.output.length+(if arguments=.atom 0 then (characterBytes (extendedByte 13)).length else 0)≤262144)
    (markerEvents : w.events.length+(if arguments=.atom 0 then (characterBytes (extendedByte 13)).length else 0)≤524288)
    (outputRoom : (printMarkerWorld w arguments).output.length+(AssemblyPrinter.nameRequests browserPrintContext printed).length+
      (if event then 1 else 0)≤262144)
    (eventRoom : (printMarkerWorld w arguments).events.length+(AssemblyPrinter.nameRequests browserPrintContext printed).length≤524288)
    (full : if event then 524288≤(nameWorld (hitWorld (printMarkerWorld w arguments) 34) printed).events.length
      else 262144≤(nameWorld (hitWorld (printMarkerWorld w arguments) 34) printed).output.length) :
    BrowserFailedExecution b ⟨s,caller,RepairedReader.applyCall (.atom 28) arguments environment caller,w⟩
      (nameHostFault event
        (printPrefixStore printer.toPrintRuntime (scanTickStore env.toScanRuntime s fuel steps)
          (fuel-1) (steps+1) (printed.length+2))
        (nameWorld (hitWorld (printMarkerWorld (hitWorld w 17) arguments) 34) printed) byte) := by
  let s1:=scanTickStore env.toScanRuntime s fuel steps
  let f:=setLocalFrame (setLocalFrame (applyPrintEntryFrame env.inst arguments environment) 6
    (.int32 (runtimeWord (.atom offset)))) 7 (.int32 (runtimeWord tail))
  let rest:=toEList applyAfterPrint
  have positive : 0<fuel := by omega
  obtain ⟨entryActions,entry⟩:=RepairedReader.apply_print_call_prefix env semantic fuel finish steps cache pending scratch hits
    s m caller b w arguments environment (.atom offset) tail state memory positive instanceEq found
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
  have savedFirst : f.locs[6]?=some (.int32 (runtimeWord (.atom offset))) := by simp [f,setLocalFrame,applyPrintEntryFrame,nZeros]
  have locals : 9<f.locs.length := by simp [f,setLocalFrame,applyPrintEntryFrame,nZeros]
  have body:=apply_print_body_atom_host_limit_failure env printer b bindings semantic m arguments environment offset
    printed byte tailName event (fuel-1) finish (steps+1) cache pending scratch hits s1 f w
    (state.afterTick positive) rfl (memory.fetch_encoded found).1 savedArguments savedFirst savedEnvironment locals
    stored nonzero atom capacity (by omega) noMutations markerOutput markerEvents outputRoom eventRoom full
  have wrapped:=((((body.label 0 []).append rest).label 1 []).native caller 1)
  have whole:=wrapped.before (BrowserRun.tail entry (.internal enter))
  simpa only [RepairedReader.applyCall,RepairedReader.evaluationCall,vToEList,List.map_cons,List.map_nil,
    runtimeWord,SlispCompiler.pointerWord,const32,s1,show BitVec.ofNat 32 28=(28:I32) from rfl] using whole

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.apply_print_arguments_host_prefix
#print axioms SectorLisp.WasmBridge.apply_print_body_atom_host_limit_failure

#print axioms SectorLisp.WasmBridge.apply_print_atom_host_limit_failure
