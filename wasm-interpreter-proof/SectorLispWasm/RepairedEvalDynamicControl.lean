import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedEvaluatorRuntime

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

def dynamicIncrement : Wasm.Expr := [.getGlobal 11,.const (.int32 1),.binop .i32 (.i .add),.setGlobal 11]
def dynamicRest : Wasm.Expr := EvalCallBody.dynamic.drop 10
def dynamicFields : Wasm.Expr := [.getLocal 0,.call 10,.setLocal 2,.getLocal 0,.call 11,.setLocal 3]
def dynamicEntryFrame (inst : Instance) (p environment : Ptr) : Frame :=
  {inst:=inst,locs:=[.int32 (runtimeWord p),.int32 (runtimeWord environment),.int32 0,.int32 0]}
def dynamicFieldsFrame (inst : Instance) (p environment function arguments : Ptr) : Frame :=
  {inst:=inst,locs:=[.int32 (runtimeWord p),.int32 (runtimeWord environment),.int32 (runtimeWord function),.int32 (runtimeWord arguments)]}

theorem dynamic_prefix_exact : EvalCallBody.dynamic=dynamicIncrement++dynamicFields++dynamicRest := rfl

/-- Both complete native field calls save the original node function/arguments in locals2/3. -/
theorem dynamic_fields_correct (env : EvaluatorRuntime) (st : AssemblyLisp.EvalState) (fuel finish : Nat)
    (steps cache pending scratch hits : I32) (s : StoreRecord) (m : Memory) (p environment function arguments : Ptr)
    (state : EvaluatorState env st.data.next fuel finish steps cache pending scratch hits s m)
    (memory : EvalMemory st m) (found : AssemblyLisp.fetch st p=some (function,arguments)) :
    ReduceTrans (s,dynamicEntryFrame env.inst p environment,toEList dynamicFields)
      (s,dynamicFieldsFrame env.inst p environment function arguments,[]) := by
  let f:=dynamicEntryFrame env.inst p environment
  let f2:=setLocalFrame f 2 (.int32 (runtimeWord function))
  have fields:=memory.fields state.toReadRuntimeState f rfl found
  have car:=binding_field_save s f (runtimeWord p) (runtimeWord function) 0 10 2
    (by simp [f,dynamicEntryFrame]) (by simp [f,dynamicEntryFrame]) fields.1
  have fields2:=memory.fields state.toReadRuntimeState f2 rfl found
  have cdr:=binding_field_save s f2 (runtimeWord p) (runtimeWord arguments) 0 11 3
    (by simp [f2,f,setLocalFrame,dynamicEntryFrame]) (by simp [f2,f,setLocalFrame,dynamicEntryFrame]) fields2.2
  have run:=(reduceTrans_append car (toEList [.getLocal 0,.call 11,.setLocal 3])).trans cdr
  simpa only [ReduceTrans,ReduceTuple,dynamicFields,toEList,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
    f,f2,setLocalFrame,dynamicEntryFrame,dynamicFieldsFrame,List.set_cons_zero,List.set_cons_succ] using run

/-- Complete actual native call21, dynamic counter increment and both source-derived
field reads reach the exact QUOTE/COND/application continuation. No future run is assumed. -/
theorem dynamic_call_prefix (env : EvaluatorRuntime) (st : AssemblyLisp.EvalState) (fuel finish : Nat)
    (steps cache pending scratch hits : I32) (s : StoreRecord) (m : Memory) (caller : Frame)
    (p environment function arguments : Ptr)
    (state : EvaluatorState env st.data.next fuel finish steps cache pending scratch hits s m)
    (memory : EvalMemory st m) (instanceEq : caller.inst=env.inst)
    (found : AssemblyLisp.fetch st p=some (function,arguments)) :
    ReduceTrans (s,caller,[const32 (runtimeWord p),const32 (runtimeWord environment),.basic (.call 21)])
      (writeGlobal s 11 {env.dynamicTemplate with val:=.int32 hits} (.int32 (hits+1)),caller,
        [.local 1 (dynamicFieldsFrame env.inst p environment function arguments)
          [.label 1 [] (toEList dynamicRest)]]) := by
  let f:=dynamicEntryFrame env.inst p environment
  let s1:=writeGlobal s 11 {env.dynamicTemplate with val:=.int32 hits} (.int32 (hits+1))
  have call : ReduceTuple (s,caller,[const32 (runtimeWord p),const32 (runtimeWord environment),.basic (.call 21)])
      (s,caller,[const32 (runtimeWord p),const32 (runtimeWord environment),.invoke env.dynamicAddress]) :=
    reduce_context (Reduce.call (by rw [instanceEq]; exact env.dynamicBinding))
      [const32 (runtimeWord p),const32 (runtimeWord environment)] [] rfl
  have invoke : ReduceTuple (s,caller,[const32 (runtimeWord p),const32 (runtimeWord environment),.invoke env.dynamicAddress])
      (s,caller,[.local 1 f [.label 1 [] (toEList EvalCallBody.dynamic)]]) := by
    have run : ReduceTuple (s,caller,[const32 (runtimeWord p),const32 (runtimeWord environment),.invoke env.dynamicAddress])
        (s,caller,[.local 1 {inst:=env.inst,locs:=[.int32 (runtimeWord p),.int32 (runtimeWord environment)]++nZeros [.i32,.i32]}
          [.label 1 [] (toEList EvalCallBody.dynamic)]]) := Reduce.invokeNative (.funcNative env.inst (.tf [.i32,.i32] [.i32]) [.i32,.i32] EvalCallBody.dynamic)
      [.i32,.i32] [.i32,.i32] [.int32 (runtimeWord p),.int32 (runtimeWord environment)] 2 2
      (nZeros [.i32,.i32]) env.inst (by rw [state.funcs]; exact env.dynamicClosure)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
    simpa [ReduceTuple,f,dynamicEntryFrame,nZeros,Int.zero,bitzero,const32] using run
  have increment : ReduceTrans (s,f,toEList dynamicIncrement) (s1,f,[]) := evaluator_dynamic_increment state f rfl
  have fields:=dynamic_fields_correct env st fuel finish steps cache pending scratch (hits+1) s1 m
    p environment function arguments state.afterDynamic memory found
  have prelude:=(reduceTrans_append increment (toEList (dynamicFields++dynamicRest))).trans
    (reduceTrans_append fields (toEList dynamicRest))
  have body : ReduceTrans (s,f,toEList EvalCallBody.dynamic)
      (s1,dynamicFieldsFrame env.inst p environment function arguments,toEList dynamicRest) := by
    simpa only [ReduceTrans,ReduceTuple,dynamic_prefix_exact,toEList,List.map_append,List.nil_append,List.append_assoc] using prelude
  have entered : ReduceTrans (s,caller,[const32 (runtimeWord p),const32 (runtimeWord environment),.basic (.call 21)])
      (s,caller,[.local 1 f [.label 1 [] (toEList EvalCallBody.dynamic)]]) := .tail (.tail .refl call) invoke
  exact entered.trans (reduceTrans_native_context body caller 1)

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.dynamic_prefix_exact
#print axioms SectorLisp.WasmBridge.RepairedReader.dynamic_fields_correct
#print axioms SectorLisp.WasmBridge.RepairedReader.dynamic_call_prefix
