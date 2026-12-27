import SectorLispWasm.ObjectCellTailHostFailure
import SectorLispWasm.RepairedApplyPrintCellHostFailure

namespace SectorLisp.WasmBridge
open Wasm IrisWasm SlispCompiler.Wasm

/-- Real PRINT28 hit17/register packing and BOTH marker cases construct the
cell object34 prefix, with exact frame/world and no child execution premise. -/
theorem apply_print_body_cell_tail_prefix (env : RepairedReader.EvaluatorRuntime) (printer : ListRuntime)
    (b : HostBindings) (bindings : RepairedReader.EvaluatorPrintBindings env printer)
    (semantic : AssemblyLisp.EvalState) (m : Memory) (arguments environment : Ptr) (index : Nat)
    (fuel finish : Nat) (steps cache pending scratch hits : I32) (s : StoreRecord) (f : Frame) (w : HostWorld)
    (state : RepairedReader.EvaluatorState env semantic.data.next fuel finish steps cache pending scratch hits s m)
    (instanceEq : f.inst=env.inst) (encoded : Encodable arguments)
    (savedArguments : f.locs[1]?=some (.int32 (runtimeWord arguments)))
    (savedFirst : f.locs[6]?=some (.int32 (runtimeWord (.cell index))))
    (savedEnvironment : f.locs[2]?=some (.int32 (runtimeWord environment))) (locals : 9<f.locs.length)
    (noMutations : w.mutations=[])
    (markerOutput : w.output.length+(if arguments=.atom 0 then (characterBytes (extendedByte 13)).length else 0)≤262144)
    (markerEvents : w.events.length+(if arguments=.atom 0 then (characterBytes (extendedByte 13)).length else 0)≤524288) :
    ∃ actions f', BrowserRun b actions
      ⟨s,f,toEList ([.const (.int32 17),.call 3]++applyPrintInit++applyPrintOutput),w⟩
      ⟨s,f',objectPrintCode (.cell index) (printMarkerRegisters ⟨28,X86.encodePtr environment⟩ arguments),
        printMarkerWorld (hitWorld w 17) arguments⟩ ∧ f'.inst=printer.inst := by
  let initial : AssemblyPrinter.PrintRegisters:=⟨28,X86.encodePtr environment⟩
  let f9:=setLocalFrame f 9 (.int32 (registerWord initial))
  let w1:=hitWorld w 17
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
  exact ⟨_,f',before,instance'⟩

/-- Complete PRINT28 constructs BOTH markers and ANY finite ORIGINAL
successful head, then an actual dotted atomic name-prefix host fault.
Exact head/fault states, earlier I/O, frames and decoder/return remain pending;
no head IH, child failure, future run or successor state. Initial source/raw
memory/fuel/separate host capacities/no mutations and other failures explicit. -/
theorem apply_print_body_original_head_dotted_host_limit_failure (env : RepairedReader.EvaluatorRuntime) (printer : ListRuntime)
    (b : HostBindings) (bindings : RepairedReader.EvaluatorPrintBindings env printer)
    (semantic : AssemblyLisp.EvalState) (names : X86.SymbolNames) (m : Memory)
    (memory : PrintMemory semantic names m) (arguments environment : Ptr) (index : Nat) (head : Ptr) (offset : Nat)
    (middle : AssemblyPrinter.PrintRegisters)
    (headRequests : List X86.TeletypeRequest) (headCost : Nat)
    (found : semantic.data.heap index=some (head,.atom offset)) (different : offset≠0)
    (headSource : PrintObjectCost browserPrintContext semantic names head
      (AssemblyPrinter.putCharacter (printMarkerRegisters ⟨28,X86.encodePtr environment⟩ arguments) 40) middle headRequests headCost)
    (printed : List X86.Byte) (byte : X86.Byte) (tailName : List X86.Byte) (event : Bool)
    (spelling : names offset=some (printed++byte::tailName)) (nonzero : ∀ ch∈printed++[byte],ch≠0)
    (fuel finish : Nat) (steps cache pending scratch hits : I32) (s : StoreRecord) (f : Frame) (w : HostWorld)
    (state : RepairedReader.EvaluatorState env semantic.data.next fuel finish steps cache pending scratch hits s m)
    (instanceEq : f.inst=env.inst) (encoded : Encodable arguments)
    (savedArguments : f.locs[1]?=some (.int32 (runtimeWord arguments)))
    (savedFirst : f.locs[6]?=some (.int32 (runtimeWord (.cell index))))
    (savedEnvironment : f.locs[2]?=some (.int32 (runtimeWord environment))) (locals : 9<f.locs.length)
    (enough : headCost+2+(printed.length+2)≤fuel) (noMutations : w.mutations=[])
    (markerOutput : w.output.length+(if arguments=.atom 0 then (characterBytes (extendedByte 13)).length else 0)≤262144)
    (markerEvents : w.events.length+(if arguments=.atom 0 then (characterBytes (extendedByte 13)).length else 0)≤524288)
    (outputRoom : (printMarkerWorld w arguments).output.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+headRequests.length+
      1+(AssemblyPrinter.nameRequests browserPrintContext printed).length+(if event then 1 else 0)≤262144)
    (eventRoom : (printMarkerWorld w arguments).events.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+headRequests.length+
      1+(AssemblyPrinter.nameRequests browserPrintContext printed).length≤524288)
    (full : if event then 524288≤(printMarkerWorld w arguments).events.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+
        headRequests.length+1+(AssemblyPrinter.nameRequests browserPrintContext printed).length
      else 262144≤(printMarkerWorld w arguments).output.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+
        headRequests.length+1+(AssemblyPrinter.nameRequests browserPrintContext printed).length) :
    ∃ s1 w1,
      ListRuntimeState printer semantic.data.next (fuel-(headCost+2)) (steps+BitVec.ofNat 32 (headCost+2)) s1 m ∧
      PrintEffects w w1 ((if arguments=.atom 0 then AssemblyPrinter.characterRequests browserPrintContext 13 else [])++
        (AssemblyPrinter.characterRequests browserPrintContext 40++headRequests)) ∧
      PrintStoreFrame s s1 ∧
      let fault:=nameHostFault event
        (printPrefixStore printer.toPrintRuntime s1 (fuel-(headCost+2)) (steps+BitVec.ofNat 32 (headCost+2)) (printed.length+2))
        (nameWorld (hitWorld (characterWorld (hitWorld w1 37) (extendedByte 249)) 34) printed) byte
      ListRuntimeState printer semantic.data.next (fuel-(headCost+2)-(printed.length+2))
        (steps+BitVec.ofNat 32 (headCost+2)+BitVec.ofNat 32 (printed.length+2)) fault.store m ∧
      PrintStoreFrame s fault.store ∧ BrowserFailedExecution b ⟨s,f,toEList EvalCallBody.print,w⟩ fault := by
  obtain ⟨_,f',before,instance'⟩:=apply_print_body_cell_tail_prefix env printer b bindings semantic m arguments environment index
    fuel finish steps cache pending scratch hits s f w state instanceEq encoded savedArguments savedFirst savedEnvironment locals
    noMutations markerOutput markerEvents
  let initial : AssemblyPrinter.PrintRegisters:=⟨28,X86.encodePtr environment⟩
  let marked:=printMarkerWorld (hitWorld w 17) arguments
  have output : marked.output=(printMarkerWorld w arguments).output := by
    by_cases empty : arguments=.atom 0 <;> simp [marked,printMarkerWorld,empty,characterWorld,hitWorld]
  have events : marked.events=(printMarkerWorld w arguments).events := by
    by_cases empty : arguments=.atom 0 <;> simp [marked,printMarkerWorld,empty,characterWorld,hitWorld]
  have noMutations1 : marked.mutations=[] := by
    by_cases empty : arguments=.atom 0 <;> simpa [marked,printMarkerWorld,empty,characterWorld,hitWorld] using noMutations
  obtain ⟨s1,w1,headState,effects,frame,faultState,faultFrame,failed⟩:=
    object_cell_original_head_dotted_host_limit_failure printer b semantic names m memory
      index head offset (printMarkerRegisters initial arguments) middle headRequests headCost found different headSource
      printed byte tailName event spelling nonzero fuel steps s f' marked (state.toPrinter bindings) instance' enough noMutations1
      (by rw [output];exact outputRoom) (by rw [events];exact eventRoom)
      (by cases event <;> simp only [Bool.false_eq_true,ite_false,ite_true] at full ⊢
          · rw [output];exact full
          · rw [events];exact full)
  have markerEffects : PrintEffects w marked
      (if arguments=.atom 0 then AssemblyPrinter.characterRequests browserPrintContext 13 else []) := by
    by_cases empty : arguments=.atom 0
    · simpa only [marked,printMarkerWorld,empty,ite_true,List.nil_append] using
        (PrintEffects.hit w 17).trans (PrintEffects.character (hitWorld w 17) 13)
    · simpa only [marked,printMarkerWorld,ite_eq_right empty] using PrintEffects.hit w 17
  let afterOutput : List AdministrativeInstruction:=[const32 65535,.basic (.binop .i32 (.i .and)),.basic (.call 8),.basic .return_]
  have whole:=(failed.append afterOutput).before (browser_run_append before afterOutput)
  refine ⟨s1,w1,headState,markerEffects.trans effects,frame,faultState,faultFrame,?_⟩
  simpa only [apply_print_local_split,applyPrintOutput,applyPrintFinish,toEList,List.map_append,List.map_cons,List.map_nil,
      List.append_assoc,List.cons_append,List.nil_append,appendBrowserConfig,afterOutput,const32] using whole

/-- Complete PRINT28 constructs BOTH markers and ANY finite ORIGINAL
successful head, then an actual cons atomic name-prefix host fault.
Exact head/fault states, earlier I/O, frames and decoder/return remain pending;
no head IH, child failure, future run or successor state. Initial source/raw
memory/fuel/separate host capacities/no mutations and other failures explicit. -/
theorem apply_print_body_original_head_cons_host_limit_failure (env : RepairedReader.EvaluatorRuntime) (printer : ListRuntime)
    (b : HostBindings) (bindings : RepairedReader.EvaluatorPrintBindings env printer)
    (semantic : AssemblyLisp.EvalState) (names : X86.SymbolNames) (m : Memory) (memory : PrintMemory semantic names m) (arguments environment : Ptr)
    (index tailIndex : Nat) (head tail : Ptr) (offset : Nat)
    (middle : AssemblyPrinter.PrintRegisters)
    (headRequests : List X86.TeletypeRequest) (headCost : Nat)
    (found : semantic.data.heap index=some (head,.cell tailIndex))
    (tailFound : semantic.data.heap tailIndex=some (.atom offset,tail))
    (headSource : PrintObjectCost browserPrintContext semantic names head
      (AssemblyPrinter.putCharacter (printMarkerRegisters ⟨28,X86.encodePtr environment⟩ arguments) 40) middle headRequests headCost)
    (printed : List X86.Byte) (byte : X86.Byte) (tailName : List X86.Byte) (event : Bool)
    (spelling : names offset=some (printed++byte::tailName)) (nonzero : ∀ ch∈printed++[byte],ch≠0)
    (fuel finish : Nat) (steps cache pending scratch hits : I32) (s : StoreRecord) (f : Frame) (w : HostWorld)
    (state : RepairedReader.EvaluatorState env semantic.data.next fuel finish steps cache pending scratch hits s m)
    (instanceEq : f.inst=env.inst) (encoded : Encodable arguments)
    (savedArguments : f.locs[1]?=some (.int32 (runtimeWord arguments)))
    (savedFirst : f.locs[6]?=some (.int32 (runtimeWord (.cell index))))
    (savedEnvironment : f.locs[2]?=some (.int32 (runtimeWord environment))) (locals : 9<f.locs.length)
    (enough : headCost+2+(printed.length+3)≤fuel) (noMutations : w.mutations=[])
    (markerOutput : w.output.length+(if arguments=.atom 0 then (characterBytes (extendedByte 13)).length else 0)≤262144)
    (markerEvents : w.events.length+(if arguments=.atom 0 then (characterBytes (extendedByte 13)).length else 0)≤524288)
    (outputRoom : (printMarkerWorld w arguments).output.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+headRequests.length+
      1+(AssemblyPrinter.nameRequests browserPrintContext printed).length+(if event then 1 else 0)≤262144)
    (eventRoom : (printMarkerWorld w arguments).events.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+headRequests.length+
      1+(AssemblyPrinter.nameRequests browserPrintContext printed).length≤524288)
    (full : if event then 524288≤(printMarkerWorld w arguments).events.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+
        headRequests.length+1+(AssemblyPrinter.nameRequests browserPrintContext printed).length
      else 262144≤(printMarkerWorld w arguments).output.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+
        headRequests.length+1+(AssemblyPrinter.nameRequests browserPrintContext printed).length) :
    ∃ s1 w1,
      ListRuntimeState printer semantic.data.next (fuel-(headCost+2)) (steps+BitVec.ofNat 32 (headCost+2)) s1 m ∧
      PrintEffects w w1 ((if arguments=.atom 0 then AssemblyPrinter.characterRequests browserPrintContext 13 else [])++
        (AssemblyPrinter.characterRequests browserPrintContext 40++headRequests)) ∧ PrintStoreFrame s s1 ∧
      let fault:=nameHostFault event
        (printPrefixStore printer.toPrintRuntime s1 (fuel-(headCost+2)) (steps+BitVec.ofNat 32 (headCost+2)) (printed.length+3))
        (nameWorld (hitWorld (characterWorld (hitWorld w1 36) (extendedByte 32)) 34) printed) byte
      ListRuntimeState printer semantic.data.next (fuel-(headCost+2)-(printed.length+3))
        (steps+BitVec.ofNat 32 (headCost+2)+BitVec.ofNat 32 (printed.length+3)) fault.store m ∧
      PrintStoreFrame s fault.store ∧ BrowserFailedExecution b ⟨s,f,toEList EvalCallBody.print,w⟩ fault := by
  obtain ⟨_,f',before,instance'⟩:=apply_print_body_cell_tail_prefix env printer b bindings semantic m arguments environment index
    fuel finish steps cache pending scratch hits s f w state instanceEq encoded savedArguments savedFirst savedEnvironment locals
    noMutations markerOutput markerEvents
  let initial : AssemblyPrinter.PrintRegisters:=⟨28,X86.encodePtr environment⟩
  let marked:=printMarkerWorld (hitWorld w 17) arguments
  have output : marked.output=(printMarkerWorld w arguments).output := by
    by_cases empty : arguments=.atom 0 <;> simp [marked,printMarkerWorld,empty,characterWorld,hitWorld]
  have events : marked.events=(printMarkerWorld w arguments).events := by
    by_cases empty : arguments=.atom 0 <;> simp [marked,printMarkerWorld,empty,characterWorld,hitWorld]
  have noMutations1 : marked.mutations=[] := by
    by_cases empty : arguments=.atom 0 <;> simpa [marked,printMarkerWorld,empty,characterWorld,hitWorld] using noMutations
  obtain ⟨s1,w1,headState,effects,frame,faultState,faultFrame,failed⟩:=
    object_cell_original_head_cons_host_limit_failure printer b semantic names m memory
      index tailIndex head tail offset (printMarkerRegisters initial arguments) middle headRequests headCost found tailFound headSource
      printed byte tailName event spelling nonzero fuel steps s f' marked (state.toPrinter bindings) instance' enough noMutations1
      (by rw [output];exact outputRoom) (by rw [events];exact eventRoom)
      (by cases event <;> simp only [Bool.false_eq_true,ite_false,ite_true] at full ⊢
          · rw [output];exact full
          · rw [events];exact full)
  have markerEffects : PrintEffects w marked
      (if arguments=.atom 0 then AssemblyPrinter.characterRequests browserPrintContext 13 else []) := by
    by_cases empty : arguments=.atom 0
    · simpa only [marked,printMarkerWorld,empty,ite_true,List.nil_append] using
        (PrintEffects.hit w 17).trans (PrintEffects.character (hitWorld w 17) 13)
    · simpa only [marked,printMarkerWorld,ite_eq_right empty] using PrintEffects.hit w 17
  let afterOutput : List AdministrativeInstruction:=[const32 65535,.basic (.binop .i32 (.i .and)),.basic (.call 8),.basic .return_]
  have whole:=(failed.append afterOutput).before (browser_run_append before afterOutput)
  refine ⟨s1,w1,headState,markerEffects.trans effects,frame,faultState,faultFrame,?_⟩
  simpa only [apply_print_local_split,applyPrintOutput,applyPrintFinish,toEList,List.map_append,List.map_cons,List.map_nil,
      List.append_assoc,List.cons_append,List.nil_append,appendBrowserConfig,afterOutput,const32] using whole

/-- Complete actual Apply19 tick/dispatch/BOTH argument reads and PRINT28
BOTH markers precede an arbitrary finite ORIGINAL successful head then actual
dotted atomic name-prefix host failure. Exact headCost+3/full head-fault
states/I/O/frames/all suspended native/decoder/return contexts; no head IH,
child failure, future run or successor state. Other original duties explicit. -/
theorem apply_print_original_head_dotted_host_limit_failure (env : RepairedReader.EvaluatorRuntime) (printer : ListRuntime)
    (b : HostBindings) (bindings : RepairedReader.EvaluatorPrintBindings env printer)
    (semantic : AssemblyLisp.EvalState) (names : X86.SymbolNames) (m : Memory)
    (memory : RepairedReader.EvalMemory semantic m) (printMemory : PrintMemory semantic names m) (arguments environment : Ptr) (index : Nat) (head : Ptr) (offset : Nat)
    (argumentTail : Ptr) (middle : AssemblyPrinter.PrintRegisters)
    (headRequests : List X86.TeletypeRequest) (headCost : Nat)
    (found : semantic.data.heap index=some (head,.atom offset)) (different : offset≠0)
    (argumentFound : AssemblyLisp.fetch semantic arguments=some (.cell index,argumentTail))
    (headSource : PrintObjectCost browserPrintContext semantic names head
      (AssemblyPrinter.putCharacter (printMarkerRegisters ⟨28,X86.encodePtr environment⟩ arguments) 40) middle headRequests headCost)
    (printed : List X86.Byte) (byte : X86.Byte) (tailName : List X86.Byte) (event : Bool)
    (spelling : names offset=some (printed++byte::tailName)) (nonzero : ∀ ch∈printed++[byte],ch≠0)
    (fuel finish : Nat) (steps cache pending scratch hits : I32) (s : StoreRecord) (caller : Frame) (w : HostWorld)
    (state : RepairedReader.EvaluatorState env semantic.data.next fuel finish steps cache pending scratch hits s m)
    (instanceEq : caller.inst=env.inst)
    (enough : headCost+3+(printed.length+2)≤fuel) (noMutations : w.mutations=[])
    (markerOutput : w.output.length+(if arguments=.atom 0 then (characterBytes (extendedByte 13)).length else 0)≤262144)
    (markerEvents : w.events.length+(if arguments=.atom 0 then (characterBytes (extendedByte 13)).length else 0)≤524288)
    (outputRoom : (printMarkerWorld w arguments).output.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+headRequests.length+
      1+(AssemblyPrinter.nameRequests browserPrintContext printed).length+(if event then 1 else 0)≤262144)
    (eventRoom : (printMarkerWorld w arguments).events.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+headRequests.length+
      1+(AssemblyPrinter.nameRequests browserPrintContext printed).length≤524288)
    (full : if event then 524288≤(printMarkerWorld w arguments).events.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+
        headRequests.length+1+(AssemblyPrinter.nameRequests browserPrintContext printed).length
      else 262144≤(printMarkerWorld w arguments).output.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+
        headRequests.length+1+(AssemblyPrinter.nameRequests browserPrintContext printed).length) :
    ∃ s1 w1,
      ListRuntimeState printer semantic.data.next (fuel-(headCost+3)) (steps+BitVec.ofNat 32 (headCost+3)) s1 m ∧
      PrintEffects w w1 ((if arguments=.atom 0 then AssemblyPrinter.characterRequests browserPrintContext 13 else [])++
        (AssemblyPrinter.characterRequests browserPrintContext 40++headRequests)) ∧
      PrintStoreFrame s s1 ∧
      let fault:=nameHostFault event
        (printPrefixStore printer.toPrintRuntime s1 (fuel-(headCost+3)) (steps+BitVec.ofNat 32 (headCost+3)) (printed.length+2))
        (nameWorld (hitWorld (characterWorld (hitWorld w1 37) (extendedByte 249)) 34) printed) byte
      ListRuntimeState printer semantic.data.next (fuel-(headCost+3)-(printed.length+2))
        (steps+BitVec.ofNat 32 (headCost+3)+BitVec.ofNat 32 (printed.length+2)) fault.store m ∧
      PrintStoreFrame s fault.store ∧ BrowserFailedExecution b ⟨s,caller,RepairedReader.applyCall (.atom 28) arguments environment caller,w⟩ fault := by
  let ticked:=scanTickStore env.toScanRuntime s fuel steps
  let f:=setLocalFrame (setLocalFrame (applyPrintEntryFrame env.inst arguments environment) 6
    (.int32 (runtimeWord (.cell index)))) 7 (.int32 (runtimeWord argumentTail))
  let rest:=toEList applyAfterPrint
  have positive : 0<fuel := by omega
  obtain ⟨_,entry⟩:=RepairedReader.apply_print_call_prefix env semantic fuel finish steps cache pending scratch hits
    s m caller b w arguments environment (.cell index) argumentTail state memory positive instanceEq argumentFound
  have enter : ReduceTuple
      (ticked,caller,[.local 1 f [.label 1 [] ([.basic (.block (.result none) EvalCallBody.print)]++rest)]])
      (ticked,caller,[.local 1 f [.label 1 [] ([.label 0 [] (toEList EvalCallBody.print)]++rest)]]) :=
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
  obtain ⟨s1,w1,headState,effects,frame,faultState,faultFrame,failed⟩:=
    apply_print_body_original_head_dotted_host_limit_failure env printer b bindings semantic names m printMemory
      arguments environment index head offset middle headRequests headCost found different headSource printed byte tailName event spelling nonzero
      (fuel-1) finish (steps+1) cache pending scratch hits ticked f w (state.afterTick positive) rfl
      (memory.fetch_encoded argumentFound).1 savedArguments savedFirst savedEnvironment locals (by omega)
      noMutations markerOutput markerEvents outputRoom eventRoom full
  have fuelEq : fuel-1-(headCost+2)=fuel-(headCost+3) := by omega
  have stepsEq : steps+1+BitVec.ofNat 32 (headCost+2)=steps+BitVec.ofNat 32 (headCost+3) := name_steps_add steps (headCost+2)
  rw [fuelEq,stepsEq] at headState faultState faultFrame failed
  have tickFrame : PrintStoreFrame s ticked := by
    refine ⟨?_,rfl⟩
    intro index differentFuel differentSteps
    unfold ticked scanTickStore tickStore
    rw [global_write_other _ _ _ _ _ differentSteps.symm,global_write_other _ _ _ _ _ differentFuel.symm]
  have wrapped:=((((failed.label 0 []).append rest).label 1 []).native caller 1)
  have whole:=wrapped.before (BrowserRun.tail entry (.internal enter))
  refine ⟨s1,w1,headState,effects,tickFrame.trans frame,faultState,tickFrame.trans faultFrame,?_⟩
  simpa only [RepairedReader.applyCall,RepairedReader.evaluationCall,vToEList,List.map_cons,List.map_nil,
      runtimeWord,SlispCompiler.pointerWord,const32,ticked,show BitVec.ofNat 32 28=(28:I32) from rfl] using whole

/-- Complete actual Apply19 tick/dispatch/BOTH argument reads and PRINT28
BOTH markers precede an arbitrary finite ORIGINAL successful head then actual
cons atomic name-prefix host failure. Exact headCost+3/full head-fault
states/I/O/frames/all suspended native/decoder/return contexts; no head IH,
child failure, future run or successor state. Other original duties explicit. -/
theorem apply_print_original_head_cons_host_limit_failure (env : RepairedReader.EvaluatorRuntime) (printer : ListRuntime)
    (b : HostBindings) (bindings : RepairedReader.EvaluatorPrintBindings env printer)
    (semantic : AssemblyLisp.EvalState) (names : X86.SymbolNames) (m : Memory) (memory : RepairedReader.EvalMemory semantic m) (printMemory : PrintMemory semantic names m) (arguments environment : Ptr)
    (index tailIndex : Nat) (head tail : Ptr) (offset : Nat)
    (argumentTail : Ptr) (middle : AssemblyPrinter.PrintRegisters)
    (headRequests : List X86.TeletypeRequest) (headCost : Nat)
    (found : semantic.data.heap index=some (head,.cell tailIndex))
    (tailFound : semantic.data.heap tailIndex=some (.atom offset,tail))
    (argumentFound : AssemblyLisp.fetch semantic arguments=some (.cell index,argumentTail))
    (headSource : PrintObjectCost browserPrintContext semantic names head
      (AssemblyPrinter.putCharacter (printMarkerRegisters ⟨28,X86.encodePtr environment⟩ arguments) 40) middle headRequests headCost)
    (printed : List X86.Byte) (byte : X86.Byte) (tailName : List X86.Byte) (event : Bool)
    (spelling : names offset=some (printed++byte::tailName)) (nonzero : ∀ ch∈printed++[byte],ch≠0)
    (fuel finish : Nat) (steps cache pending scratch hits : I32) (s : StoreRecord) (caller : Frame) (w : HostWorld)
    (state : RepairedReader.EvaluatorState env semantic.data.next fuel finish steps cache pending scratch hits s m)
    (instanceEq : caller.inst=env.inst)
    (enough : headCost+3+(printed.length+3)≤fuel) (noMutations : w.mutations=[])
    (markerOutput : w.output.length+(if arguments=.atom 0 then (characterBytes (extendedByte 13)).length else 0)≤262144)
    (markerEvents : w.events.length+(if arguments=.atom 0 then (characterBytes (extendedByte 13)).length else 0)≤524288)
    (outputRoom : (printMarkerWorld w arguments).output.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+headRequests.length+
      1+(AssemblyPrinter.nameRequests browserPrintContext printed).length+(if event then 1 else 0)≤262144)
    (eventRoom : (printMarkerWorld w arguments).events.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+headRequests.length+
      1+(AssemblyPrinter.nameRequests browserPrintContext printed).length≤524288)
    (full : if event then 524288≤(printMarkerWorld w arguments).events.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+
        headRequests.length+1+(AssemblyPrinter.nameRequests browserPrintContext printed).length
      else 262144≤(printMarkerWorld w arguments).output.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+
        headRequests.length+1+(AssemblyPrinter.nameRequests browserPrintContext printed).length) :
    ∃ s1 w1,
      ListRuntimeState printer semantic.data.next (fuel-(headCost+3)) (steps+BitVec.ofNat 32 (headCost+3)) s1 m ∧
      PrintEffects w w1 ((if arguments=.atom 0 then AssemblyPrinter.characterRequests browserPrintContext 13 else [])++
        (AssemblyPrinter.characterRequests browserPrintContext 40++headRequests)) ∧ PrintStoreFrame s s1 ∧
      let fault:=nameHostFault event
        (printPrefixStore printer.toPrintRuntime s1 (fuel-(headCost+3)) (steps+BitVec.ofNat 32 (headCost+3)) (printed.length+3))
        (nameWorld (hitWorld (characterWorld (hitWorld w1 36) (extendedByte 32)) 34) printed) byte
      ListRuntimeState printer semantic.data.next (fuel-(headCost+3)-(printed.length+3))
        (steps+BitVec.ofNat 32 (headCost+3)+BitVec.ofNat 32 (printed.length+3)) fault.store m ∧
      PrintStoreFrame s fault.store ∧ BrowserFailedExecution b ⟨s,caller,RepairedReader.applyCall (.atom 28) arguments environment caller,w⟩ fault := by
  let ticked:=scanTickStore env.toScanRuntime s fuel steps
  let f:=setLocalFrame (setLocalFrame (applyPrintEntryFrame env.inst arguments environment) 6
    (.int32 (runtimeWord (.cell index)))) 7 (.int32 (runtimeWord argumentTail))
  let rest:=toEList applyAfterPrint
  have positive : 0<fuel := by omega
  obtain ⟨_,entry⟩:=RepairedReader.apply_print_call_prefix env semantic fuel finish steps cache pending scratch hits
    s m caller b w arguments environment (.cell index) argumentTail state memory positive instanceEq argumentFound
  have enter : ReduceTuple
      (ticked,caller,[.local 1 f [.label 1 [] ([.basic (.block (.result none) EvalCallBody.print)]++rest)]])
      (ticked,caller,[.local 1 f [.label 1 [] ([.label 0 [] (toEList EvalCallBody.print)]++rest)]]) :=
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
  obtain ⟨s1,w1,headState,effects,frame,faultState,faultFrame,failed⟩:=
    apply_print_body_original_head_cons_host_limit_failure env printer b bindings semantic names m printMemory
      arguments environment index tailIndex head tail offset middle headRequests headCost found tailFound headSource printed byte tailName event spelling nonzero
      (fuel-1) finish (steps+1) cache pending scratch hits ticked f w (state.afterTick positive) rfl
      (memory.fetch_encoded argumentFound).1 savedArguments savedFirst savedEnvironment locals (by omega)
      noMutations markerOutput markerEvents outputRoom eventRoom full
  have fuelEq : fuel-1-(headCost+2)=fuel-(headCost+3) := by omega
  have stepsEq : steps+1+BitVec.ofNat 32 (headCost+2)=steps+BitVec.ofNat 32 (headCost+3) := name_steps_add steps (headCost+2)
  rw [fuelEq,stepsEq] at headState faultState faultFrame failed
  have tickFrame : PrintStoreFrame s ticked := by
    refine ⟨?_,rfl⟩
    intro index differentFuel differentSteps
    unfold ticked scanTickStore tickStore
    rw [global_write_other _ _ _ _ _ differentSteps.symm,global_write_other _ _ _ _ _ differentFuel.symm]
  have wrapped:=((((failed.label 0 []).append rest).label 1 []).native caller 1)
  have whole:=wrapped.before (BrowserRun.tail entry (.internal enter))
  refine ⟨s1,w1,headState,effects,tickFrame.trans frame,faultState,tickFrame.trans faultFrame,?_⟩
  simpa only [RepairedReader.applyCall,RepairedReader.evaluationCall,vToEList,List.map_cons,List.map_nil,
      runtimeWord,SlispCompiler.pointerWord,const32,ticked,show BitVec.ofNat 32 28=(28:I32) from rfl] using whole

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.apply_print_body_cell_tail_prefix
#print axioms SectorLisp.WasmBridge.apply_print_body_original_head_dotted_host_limit_failure
#print axioms SectorLisp.WasmBridge.apply_print_body_original_head_cons_host_limit_failure
#print axioms SectorLisp.WasmBridge.apply_print_original_head_dotted_host_limit_failure
#print axioms SectorLisp.WasmBridge.apply_print_original_head_cons_host_limit_failure
