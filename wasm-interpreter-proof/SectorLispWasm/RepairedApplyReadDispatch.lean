import SectorLispWasm.RepairedEvaluatorRuntime
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedApplyPrintDispatch

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- The exact remaining dispatch instructions after READ23; READ returns before them. -/
def applyAfterRead : Wasm.Expr := EvalCallBody.apply.drop 23

/-- Exact Apply decomposition through the READ branch, with both unconditional argument fields. -/
theorem apply_read_split : EvalCallBody.apply=[.call 6]++
    localRelationCheck 0 32768 (.ge .u) EvalCallBody.anonymous++
    localRelationCheck 0 50 (.gt .u) EvalCallBody.resolve++applyArgumentFields++
    localRelationCheck 0 50 .eq EvalCallBody.atom++localRelationCheck 0 23 .eq EvalCallBody.read++applyAfterRead := rfl

/-- All actual preceding tag checks and both native field reads precede READ23.
No reader run or post-state is assumed. -/
theorem apply_read_dispatch (env : EvaluatorRuntime) (semantic : AssemblyLisp.EvalState)
    (fuel finish : Nat) (steps cache pending scratch hits : I32) (s : StoreRecord) (m : Memory)
    (f : Frame) (arguments first tail : Ptr)
    (state : EvaluatorState env semantic.data.next fuel finish steps cache pending scratch hits s m)
    (memory : EvalMemory semantic m) (instanceEq : f.inst=env.inst)
    (function : f.locs[0]?=some (.int32 23)) (saved : f.locs[1]?=some (.int32 (runtimeWord arguments)))
    (locals : 7<f.locs.length) (found : AssemblyLisp.fetch semantic arguments=some (first,tail)) :
    ReduceTrans (s,f,toEList (EvalCallBody.apply.drop 1))
      (s,setLocalFrame (setLocalFrame f 6 (.int32 (runtimeWord first))) 7 (.int32 (runtimeWord tail)),
        [.basic (.block (.result none) EvalCallBody.read)]++toEList applyAfterRead) := by
  let f7:=setLocalFrame (setLocalFrame f 6 (.int32 (runtimeWord first))) 7 (.int32 (runtimeWord tail))
  have function7 : f7.locs[0]?=some (.int32 23) := by
    simp only [f7,setLocalFrame_other _ 7 0 _ (by decide),setLocalFrame_other _ 6 0 _ (by decide)]; exact function
  have anonymous:=local_relation_false s f 0 23 32768 (.ge .u) EvalCallBody.anonymous function (by decide +kernel)
  have resolve:=local_relation_false s f 0 23 50 (.gt .u) EvalCallBody.resolve function (by decide +kernel)
  have fields:=apply_argument_fields env semantic fuel finish steps cache pending scratch hits s m f arguments first tail
    state memory instanceEq saved locals found
  have atom:=local_relation_false s f7 0 23 50 .eq EvalCallBody.atom function7 (by decide +kernel)
  have read:=local_relation_true s f7 0 23 23 .eq EvalCallBody.read function7 (by decide +kernel)
  have code : EvalCallBody.apply.drop 1=localRelationCheck 0 32768 (.ge .u) EvalCallBody.anonymous++
      localRelationCheck 0 50 (.gt .u) EvalCallBody.resolve++applyArgumentFields++
      localRelationCheck 0 50 .eq EvalCallBody.atom++localRelationCheck 0 23 .eq EvalCallBody.read++applyAfterRead := rfl
  have readRest:=reduceTrans_append read (toEList applyAfterRead)
  have atomRest:=(reduceTrans_append atom (toEList (localRelationCheck 0 23 .eq EvalCallBody.read++applyAfterRead))).trans readRest
  have fieldsRest:=(reduceTrans_append fields (toEList (localRelationCheck 0 50 .eq EvalCallBody.atom++
      localRelationCheck 0 23 .eq EvalCallBody.read++applyAfterRead))).trans atomRest
  have resolveRest:=(reduceTrans_append resolve (toEList (applyArgumentFields++localRelationCheck 0 50 .eq EvalCallBody.atom++
      localRelationCheck 0 23 .eq EvalCallBody.read++applyAfterRead))).trans fieldsRest
  rw [code]
  simpa only [ReduceTrans,ReduceTuple,toEList,List.map_append,List.nil_append,List.append_assoc,f7] using
    (reduceTrans_append anonymous (toEList (localRelationCheck 0 50 (.gt .u) EvalCallBody.resolve++applyArgumentFields++
      localRelationCheck 0 50 .eq EvalCallBody.atom++localRelationCheck 0 23 .eq EvalCallBody.read++applyAfterRead))).trans resolveRest

def applyReadEntryFrame (inst : Instance) (arguments environment : Ptr) : Frame :=
  {inst:=inst,locs:=[.int32 23,.int32 (runtimeWord arguments),.int32 (runtimeWord environment)]++nZeros [.i32,.i32,.i32,.i32,.i32,.i32,.i32]}

/-- Complete actual native19 invocation/tick and original dispatch through the READ
entry block. Both field calls are constructed from the source fetch, including
represented atomic/NIL arguments. No READ execution is assumed. -/
theorem apply_read_call_prefix (env : EvaluatorRuntime) (semantic : AssemblyLisp.EvalState)
    (fuel finish : Nat) (steps cache pending scratch hits : I32) (s : StoreRecord) (m : Memory)
    (caller : Frame) (b : HostBindings) (w : HostWorld) (arguments environment first tail : Ptr)
    (state : EvaluatorState env semantic.data.next fuel finish steps cache pending scratch hits s m)
    (memory : EvalMemory semantic m) (positive : 0<fuel) (instanceEq : caller.inst=env.inst)
    (found : AssemblyLisp.fetch semantic arguments=some (first,tail)) :
    ∃ actions, BrowserRun b actions
      ⟨s,caller,[const32 23,const32 (runtimeWord arguments),const32 (runtimeWord environment),.basic (.call 19)],w⟩
      ⟨scanTickStore env.toScanRuntime s fuel steps,caller,
        [.local 1 (setLocalFrame (setLocalFrame (applyReadEntryFrame env.inst arguments environment) 6
          (.int32 (runtimeWord first))) 7 (.int32 (runtimeWord tail)))
          [.label 1 [] ([.basic (.block (.result none) EvalCallBody.read)]++toEList applyAfterRead)]],w⟩ := by
  let f:=applyReadEntryFrame env.inst arguments environment
  let s1:=scanTickStore env.toScanRuntime s fuel steps
  have native:=read_native_tick_entry state.toReadRuntimeState positive caller instanceEq 19 env.applyAddress
    [.i32,.i32,.i32] [.i32,.i32,.i32,.i32,.i32,.i32,.i32]
    [.int32 23,.int32 (runtimeWord arguments),.int32 (runtimeWord environment)] (EvalCallBody.apply.drop 1)
    env.applyBinding env.applyClosure rfl
  have entered : ReduceTrans
      (s,caller,[const32 23,const32 (runtimeWord arguments),const32 (runtimeWord environment),.basic (.call 19)])
      (s1,caller,[.local 1 f [.label 1 [] (toEList (EvalCallBody.apply.drop 1))]]) := by
    simpa only [s1,f,applyReadEntryFrame,vToEList,List.map_cons,List.map_nil,List.cons_append,List.nil_append,const32] using native
  have selected:=apply_read_dispatch env semantic (fuel-1) finish (steps+1) cache pending scratch hits s1 m f
    arguments first tail (state.afterTick positive) memory rfl
    (by simp [f,applyReadEntryFrame]) (by simp [f,applyReadEntryFrame]) (by simp [f,applyReadEntryFrame,nZeros]) found
  obtain ⟨actions,run,_⟩:=browser_run_of_reduceTrans (entered.trans (reduceTrans_native_context selected caller 1)) b w
  exact ⟨actions,run⟩

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.apply_read_split
#print axioms SectorLisp.WasmBridge.RepairedReader.apply_read_dispatch
#print axioms SectorLisp.WasmBridge.RepairedReader.apply_read_call_prefix
