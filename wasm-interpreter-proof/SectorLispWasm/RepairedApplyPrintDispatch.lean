import SectorLispWasm.RepairedEvaluatorRuntime
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedPrintReturn

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

def localRelationCheck (index : Nat) (constant : I32) (op : RelopI) (yes : Wasm.Expr) : Wasm.Expr :=
  [.getLocal index,.const (.int32 constant),.relop .i32 (.i op),.if_ (.result none) yes []]

/-- The actual comparison and false branch execute without a successor-run premise. -/
theorem local_relation_false (s : StoreRecord) (f : Frame) (index : Nat) (value constant : I32)
    (op : RelopI) (yes : Wasm.Expr) (saved : f.locs[index]?=some (.int32 value))
    (condition : appRelop (.i op) (.int32 value) (.int32 constant)=false) :
    ReduceTrans (s,f,toEList (localRelationCheck index constant op yes)) (s,f,[]) := by
  let branch : AdministrativeInstruction:=.basic (.if_ (.result none) yes [])
  let compare : AdministrativeInstruction:=.basic (.relop .i32 (.i op))
  have read : ReduceTuple (s,f,toEList (localRelationCheck index constant op yes))
      (s,f,[const32 value,const32 constant,compare,branch]) :=
    reduce_append (Reduce.getLocal saved) [const32 constant,compare,branch]
  have compared : ReduceTuple (s,f,[const32 value,const32 constant,compare,branch]) (s,f,[const32 0,branch]) := by
    have step : Reduce s f [const32 value,const32 constant,compare] s f
        [const32 (wasmBool (appRelop (.i op) (.int32 value) (.int32 constant)))] :=
      .simple (.relop (v1:=.int32 value) (v2:=.int32 constant) (t:=.i32) (op:=.i op) rfl rfl rfl)
    rw [condition] at step
    exact reduce_append step [branch]
  have selected : ReduceTrans (s,f,toEList (localRelationCheck index constant op yes))
      (s,f,[.basic (.block (.result none) [])]) :=
    .tail (.tail (.tail .refl read) compared) (.simple (.ifFalse rfl))
  exact selected.trans (void_block_execution (.refl : ReduceTrans (s,f,toEList []) (s,f,[])))

/-- The actual comparison selects the original branch body. -/
theorem local_relation_true (s : StoreRecord) (f : Frame) (index : Nat) (value constant : I32)
    (op : RelopI) (yes : Wasm.Expr) (saved : f.locs[index]?=some (.int32 value))
    (condition : appRelop (.i op) (.int32 value) (.int32 constant)=true) :
    ReduceTrans (s,f,toEList (localRelationCheck index constant op yes))
      (s,f,[.basic (.block (.result none) yes)]) := by
  let branch : AdministrativeInstruction:=.basic (.if_ (.result none) yes [])
  let compare : AdministrativeInstruction:=.basic (.relop .i32 (.i op))
  have read : ReduceTuple (s,f,toEList (localRelationCheck index constant op yes))
      (s,f,[const32 value,const32 constant,compare,branch]) :=
    reduce_append (Reduce.getLocal saved) [const32 constant,compare,branch]
  have compared : ReduceTuple (s,f,[const32 value,const32 constant,compare,branch]) (s,f,[const32 1,branch]) := by
    have step : Reduce s f [const32 value,const32 constant,compare] s f
        [const32 (wasmBool (appRelop (.i op) (.int32 value) (.int32 constant)))] :=
      .simple (.relop (v1:=.int32 value) (v2:=.int32 constant) (t:=.i32) (op:=.i op) rfl rfl rfl)
    rw [condition] at step
    exact reduce_append step [branch]
  exact .tail (.tail (.tail .refl read) compared) (.simple (.ifTrue (by decide)))

def applyArgumentFields : Wasm.Expr := [.getLocal 1,.call 10,.setLocal 6,.getLocal 1,.call 11,.setLocal 7]
def applyAfterPrint : Wasm.Expr := EvalCallBody.apply.drop 27

theorem apply_print_split : EvalCallBody.apply=[.call 6]++
    localRelationCheck 0 32768 (.ge .u) EvalCallBody.anonymous++
    localRelationCheck 0 50 (.gt .u) EvalCallBody.resolve++applyArgumentFields++
    localRelationCheck 0 50 .eq EvalCallBody.atom++localRelationCheck 0 23 .eq EvalCallBody.read++
    localRelationCheck 0 28 .eq EvalCallBody.print++applyAfterPrint := rfl

/-- Original first/tail fetch constructs both full native field calls and saved locals6/7. -/
theorem apply_argument_fields (env : EvaluatorRuntime) (semantic : AssemblyLisp.EvalState)
    (fuel finish : Nat) (steps cache pending scratch hits : I32) (s : StoreRecord) (m : Memory)
    (f : Frame) (arguments first tail : Ptr)
    (state : EvaluatorState env semantic.data.next fuel finish steps cache pending scratch hits s m)
    (memory : EvalMemory semantic m) (instanceEq : f.inst=env.inst)
    (saved : f.locs[1]?=some (.int32 (runtimeWord arguments))) (locals : 7<f.locs.length)
    (found : AssemblyLisp.fetch semantic arguments=some (first,tail)) :
    ReduceTrans (s,f,toEList applyArgumentFields)
      (s,setLocalFrame (setLocalFrame f 6 (.int32 (runtimeWord first))) 7 (.int32 (runtimeWord tail)),[]) := by
  let f6:=setLocalFrame f 6 (.int32 (runtimeWord first))
  have fields:=memory.fields state.toReadRuntimeState f instanceEq found
  have head:=binding_field_save s f (runtimeWord arguments) (runtimeWord first) 1 10 6 saved (by omega) fields.1
  have fields6:=memory.fields state.toReadRuntimeState f6 instanceEq found
  have saved6 : f6.locs[1]?=some (.int32 (runtimeWord arguments)) := by
    rw [setLocalFrame_other f 6 1 (.int32 (runtimeWord first)) (by decide)]; exact saved
  have locals6 : 7<f6.locs.length := by simpa [f6,setLocalFrame] using locals
  have tailRun:=binding_field_save s f6 (runtimeWord arguments) (runtimeWord tail) 1 11 7 saved6 locals6 fields6.2
  simpa only [ReduceTrans,ReduceTuple,applyArgumentFields,toEList,List.map_cons,List.map_nil,List.cons_append,
    List.nil_append,f6] using (reduceTrans_append head (toEList [.getLocal 1,.call 11,.setLocal 7])).trans tailRun

/-- All preceding Apply19 tag checks and the unconditional original argument fetch
are executed before selecting PRINT28. No PRINT success or future state is assumed. -/
theorem apply_print_dispatch (env : EvaluatorRuntime) (semantic : AssemblyLisp.EvalState)
    (fuel finish : Nat) (steps cache pending scratch hits : I32) (s : StoreRecord) (m : Memory)
    (f : Frame) (arguments first tail : Ptr)
    (state : EvaluatorState env semantic.data.next fuel finish steps cache pending scratch hits s m)
    (memory : EvalMemory semantic m) (instanceEq : f.inst=env.inst)
    (function : f.locs[0]?=some (.int32 28)) (saved : f.locs[1]?=some (.int32 (runtimeWord arguments)))
    (locals : 7<f.locs.length) (found : AssemblyLisp.fetch semantic arguments=some (first,tail)) :
    ReduceTrans (s,f,toEList (EvalCallBody.apply.drop 1))
      (s,setLocalFrame (setLocalFrame f 6 (.int32 (runtimeWord first))) 7 (.int32 (runtimeWord tail)),
        [.basic (.block (.result none) EvalCallBody.print)]++toEList applyAfterPrint) := by
  let f7:=setLocalFrame (setLocalFrame f 6 (.int32 (runtimeWord first))) 7 (.int32 (runtimeWord tail))
  have function7 : f7.locs[0]?=some (.int32 28) := by
    simp only [f7,setLocalFrame_other _ 7 0 _ (by decide),setLocalFrame_other _ 6 0 _ (by decide)]; exact function
  have anonymous:=local_relation_false s f 0 28 32768 (.ge .u) EvalCallBody.anonymous function (by decide +kernel)
  have resolve:=local_relation_false s f 0 28 50 (.gt .u) EvalCallBody.resolve function (by decide +kernel)
  have fields:=apply_argument_fields env semantic fuel finish steps cache pending scratch hits s m f arguments first tail
    state memory instanceEq saved locals found
  have atom:=local_relation_false s f7 0 28 50 .eq EvalCallBody.atom function7 (by decide +kernel)
  have read:=local_relation_false s f7 0 28 23 .eq EvalCallBody.read function7 (by decide +kernel)
  have print:=local_relation_true s f7 0 28 28 .eq EvalCallBody.print function7 (by decide +kernel)
  have code : EvalCallBody.apply.drop 1=localRelationCheck 0 32768 (.ge .u) EvalCallBody.anonymous++
      localRelationCheck 0 50 (.gt .u) EvalCallBody.resolve++applyArgumentFields++
      localRelationCheck 0 50 .eq EvalCallBody.atom++localRelationCheck 0 23 .eq EvalCallBody.read++
      localRelationCheck 0 28 .eq EvalCallBody.print++applyAfterPrint := rfl
  have suffix:=reduceTrans_append print (toEList applyAfterPrint)
  have readRest:=(reduceTrans_append read (toEList (localRelationCheck 0 28 .eq EvalCallBody.print++applyAfterPrint))).trans suffix
  have atomRest:=(reduceTrans_append atom (toEList (localRelationCheck 0 23 .eq EvalCallBody.read++
      localRelationCheck 0 28 .eq EvalCallBody.print++applyAfterPrint))).trans readRest
  have fieldsRest:=(reduceTrans_append fields (toEList (localRelationCheck 0 50 .eq EvalCallBody.atom++
      localRelationCheck 0 23 .eq EvalCallBody.read++localRelationCheck 0 28 .eq EvalCallBody.print++applyAfterPrint))).trans atomRest
  have resolveRest:=(reduceTrans_append resolve (toEList (applyArgumentFields++localRelationCheck 0 50 .eq EvalCallBody.atom++
      localRelationCheck 0 23 .eq EvalCallBody.read++localRelationCheck 0 28 .eq EvalCallBody.print++applyAfterPrint))).trans fieldsRest
  rw [code]
  simpa only [ReduceTrans,ReduceTuple,toEList,List.map_append,List.nil_append,List.append_assoc,f7] using
    (reduceTrans_append anonymous (toEList (localRelationCheck 0 50 (.gt .u) EvalCallBody.resolve++applyArgumentFields++
      localRelationCheck 0 50 .eq EvalCallBody.atom++localRelationCheck 0 23 .eq EvalCallBody.read++
      localRelationCheck 0 28 .eq EvalCallBody.print++applyAfterPrint))).trans resolveRest

def applyPrintEntryFrame (inst : Instance) (arguments environment : Ptr) : Frame :=
  {inst:=inst,locs:=[.int32 28,.int32 (runtimeWord arguments),.int32 (runtimeWord environment)]++nZeros [.i32,.i32,.i32,.i32,.i32,.i32,.i32]}

/-- Complete actual native19 invocation/tick and original dispatch through the PRINT
entry block. Both field calls are constructed from the source fetch, including
represented atomic/NIL arguments. No PRINT execution is assumed. -/
theorem apply_print_call_prefix (env : EvaluatorRuntime) (semantic : AssemblyLisp.EvalState)
    (fuel finish : Nat) (steps cache pending scratch hits : I32) (s : StoreRecord) (m : Memory)
    (caller : Frame) (b : HostBindings) (w : HostWorld) (arguments environment first tail : Ptr)
    (state : EvaluatorState env semantic.data.next fuel finish steps cache pending scratch hits s m)
    (memory : EvalMemory semantic m) (positive : 0<fuel) (instanceEq : caller.inst=env.inst)
    (found : AssemblyLisp.fetch semantic arguments=some (first,tail)) :
    ∃ actions, BrowserRun b actions
      ⟨s,caller,[const32 28,const32 (runtimeWord arguments),const32 (runtimeWord environment),.basic (.call 19)],w⟩
      ⟨scanTickStore env.toScanRuntime s fuel steps,caller,
        [.local 1 (setLocalFrame (setLocalFrame (applyPrintEntryFrame env.inst arguments environment) 6
          (.int32 (runtimeWord first))) 7 (.int32 (runtimeWord tail)))
          [.label 1 [] ([.basic (.block (.result none) EvalCallBody.print)]++toEList applyAfterPrint)]],w⟩ := by
  let f:=applyPrintEntryFrame env.inst arguments environment
  let s1:=scanTickStore env.toScanRuntime s fuel steps
  have native:=read_native_tick_entry state.toReadRuntimeState positive caller instanceEq 19 env.applyAddress
    [.i32,.i32,.i32] [.i32,.i32,.i32,.i32,.i32,.i32,.i32]
    [.int32 28,.int32 (runtimeWord arguments),.int32 (runtimeWord environment)] (EvalCallBody.apply.drop 1)
    env.applyBinding env.applyClosure rfl
  have entered : ReduceTrans
      (s,caller,[const32 28,const32 (runtimeWord arguments),const32 (runtimeWord environment),.basic (.call 19)])
      (s1,caller,[.local 1 f [.label 1 [] (toEList (EvalCallBody.apply.drop 1))]]) := by
    simpa only [s1,f,applyPrintEntryFrame,vToEList,List.map_cons,List.map_nil,List.cons_append,List.nil_append,const32] using native
  have selected:=apply_print_dispatch env semantic (fuel-1) finish (steps+1) cache pending scratch hits s1 m f
    arguments first tail (state.afterTick positive) memory rfl
    (by simp [f,applyPrintEntryFrame]) (by simp [f,applyPrintEntryFrame]) (by simp [f,applyPrintEntryFrame,nZeros]) found
  obtain ⟨actions,run,_⟩:=browser_run_of_reduceTrans (entered.trans (reduceTrans_native_context selected caller 1)) b w
  exact ⟨actions,run⟩

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.local_relation_false
#print axioms SectorLisp.WasmBridge.RepairedReader.local_relation_true
#print axioms SectorLisp.WasmBridge.RepairedReader.apply_print_split
#print axioms SectorLisp.WasmBridge.RepairedReader.apply_argument_fields
#print axioms SectorLisp.WasmBridge.RepairedReader.apply_print_dispatch

#print axioms SectorLisp.WasmBridge.RepairedReader.apply_print_call_prefix
