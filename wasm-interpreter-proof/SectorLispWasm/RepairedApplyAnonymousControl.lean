import SectorLispWasm.RepairedEvaluatorRuntime
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedApplyResolveControl

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

def applyAfterAnonymous : Wasm.Expr := EvalCallBody.apply.drop 5

def applyAnonymousFrame (inst : Instance) (address : Nat) (arguments environment : Ptr) : Frame :=
  {inst:=inst,locs:=[.int32 (runtimeWord (.cell address)),.int32 (runtimeWord arguments),
    .int32 (runtimeWord environment)]++nZeros [.i32,.i32,.i32,.i32,.i32,.i32,.i32]}

def applyAnonymousFieldsFrame (inst : Instance) (address : Nat) (arguments environment functionTail parameters : Ptr) : Frame :=
  setLocalFrame (setLocalFrame (applyAnonymousFrame inst address arguments environment) 3
    (.int32 (runtimeWord functionTail))) 4 (.int32 (runtimeWord parameters))

def anonymousFields : Wasm.Expr := [.getLocal 0,.call 10,.drop,.getLocal 0,.call 11,.setLocal 3,
  .getLocal 3,.call 10,.setLocal 4,.getLocal 3,.call 11,.drop]
def anonymousBinding : Wasm.Expr := [.getLocal 4,.getLocal 1,.getLocal 2,.call 14]
def anonymousAfterBinding : Wasm.Expr := EvalCallBody.anonymous.drop 18

theorem apply_anonymous_split : EvalCallBody.apply=[.call 6]++
    localRelationCheck 0 32768 (.ge .u) EvalCallBody.anonymous++applyAfterAnonymous := rfl

theorem anonymous_body_split : EvalCallBody.anonymous=[.const (.int32 9),.call 3]++
    anonymousFields++anonymousBinding++anonymousAfterBinding := rfl

/-- The actual unsigned cell comparison selects the anonymous block, without any
additional canonical function-tag premise. -/
theorem apply_anonymous_select (s : StoreRecord) (f : Frame) (address : Nat)
    (saved : f.locs[0]?=some (.int32 (runtimeWord (.cell address)))) (encoded : Encodable (.cell address)) :
    ReduceTrans (s,f,toEList (EvalCallBody.apply.drop 1))
      (s,f,[.basic (.block (.result none) EvalCallBody.anonymous)]++toEList applyAfterAnonymous) := by
  have comparison : appRelop (.i (.ge .u)) (.int32 (runtimeWord (.cell address))) (.int32 32768)=true := by
    change !(decide ((runtimeWord (.cell address)).toNat<32768))=true
    have high:=copy_cell_tag address encoded
    simp [show ¬(runtimeWord (.cell address)).toNat<32768 by omega]
  have selected:=local_relation_true s f 0 (runtimeWord (.cell address)) 32768 (.ge .u)
    EvalCallBody.anonymous saved comparison
  have code : EvalCallBody.apply.drop 1=localRelationCheck 0 32768 (.ge .u) EvalCallBody.anonymous++applyAfterAnonymous := rfl
  simpa only [ReduceTrans,ReduceTuple,code,toEList,List.map_append,List.append_assoc] using
    reduceTrans_append selected (toEList applyAfterAnonymous)

/-- Actual native19 invocation and one tick reach the original anonymous block. -/
theorem apply_anonymous_call_prefix (env : EvaluatorRuntime) (st : AssemblyLisp.EvalState)
    (fuel finish : Nat) (steps cache pending scratch hits : I32) (s : StoreRecord) (m : Memory)
    (caller : Frame) (b : HostBindings) (w : HostWorld) (address : Nat) (arguments environment : Ptr)
    (state : EvaluatorState env st.data.next fuel finish steps cache pending scratch hits s m)
    (positive : 0<fuel) (instanceEq : caller.inst=env.inst) (encoded : Encodable (.cell address)) :
    ∃ actions, BrowserRun b actions
      ⟨s,caller,[const32 (runtimeWord (.cell address)),const32 (runtimeWord arguments),
        const32 (runtimeWord environment),.basic (.call 19)],w⟩
      ⟨scanTickStore env.toScanRuntime s fuel steps,caller,
        [.local 1 (applyAnonymousFrame env.inst address arguments environment)
          [.label 1 [] ([.basic (.block (.result none) EvalCallBody.anonymous)]++toEList applyAfterAnonymous)]],w⟩ := by
  let f:=applyAnonymousFrame env.inst address arguments environment
  let s1:=scanTickStore env.toScanRuntime s fuel steps
  have native:=read_native_tick_entry state.toReadRuntimeState positive caller instanceEq 19 env.applyAddress
    [.i32,.i32,.i32] [.i32,.i32,.i32,.i32,.i32,.i32,.i32]
    [.int32 (runtimeWord (.cell address)),.int32 (runtimeWord arguments),.int32 (runtimeWord environment)]
    (EvalCallBody.apply.drop 1) env.applyBinding env.applyClosure rfl
  have entered : ReduceTrans
      (s,caller,[const32 (runtimeWord (.cell address)),const32 (runtimeWord arguments),
        const32 (runtimeWord environment),.basic (.call 19)])
      (s1,caller,[.local 1 f [.label 1 [] (toEList (EvalCallBody.apply.drop 1))]]) := by
    simpa only [s1,f,applyAnonymousFrame,vToEList,List.map_cons,List.map_nil,List.cons_append,List.nil_append,const32] using native
  have selected:=apply_anonymous_select s1 f address (by simp [nZeros,applyAnonymousFrame,f,applyAnonymousFrame]) encoded
  obtain ⟨actions,run,_⟩:=browser_run_of_reduceTrans
    (entered.trans (reduceTrans_native_context selected caller 1)) b w
  exact ⟨actions,run⟩

/-- A saved local and a complete actual field call compose with the real drop. -/
theorem anonymous_field_drop (s : StoreRecord) (f : Frame) (argument result : I32) (input index : Nat)
    (saved : f.locs[input]?=some (.int32 argument))
    (field : ReduceTrans (s,f,[const32 argument,.basic (.call index)]) (s,f,[const32 result])) :
    ReduceTrans (s,f,toEList [.getLocal input,.call index,.drop]) (s,f,[]) := by
  have read : ReduceTuple (s,f,toEList [.getLocal input,.call index,.drop])
      (s,f,[const32 argument,.basic (.call index),.basic .drop]) :=
    reduce_append (Reduce.getLocal saved) [.basic (.call index),.basic .drop]
  exact ((FromMathlib.Relation.ReflTransGen.tail .refl read).trans
    (reduceTrans_append field [.basic .drop])).tail (.simple .drop)

/-- All four pre-Pairlis field calls are constructed from INITIAL source fetches.
The original function tail and parameters are saved in locals3/4. -/
theorem anonymous_fields_correct (env : EvaluatorRuntime) (st : AssemblyLisp.EvalState)
    (fuel finish : Nat) (steps cache pending scratch hits : I32) (s : StoreRecord) (m : Memory)
    (address : Nat) (arguments environment tag functionTail parameters savedBodyTail : Ptr)
    (state : EvaluatorState env st.data.next fuel finish steps cache pending scratch hits s m)
    (memory : EvalMemory st m)
    (found : AssemblyLisp.fetch st (.cell address)=some (tag,functionTail))
    (tailFound : AssemblyLisp.fetch st functionTail=some (parameters,savedBodyTail)) :
    ReduceTrans (s,applyAnonymousFrame env.inst address arguments environment,toEList anonymousFields)
      (s,applyAnonymousFieldsFrame env.inst address arguments environment functionTail parameters,[]) := by
  let f:=applyAnonymousFrame env.inst address arguments environment
  let f3:=setLocalFrame f 3 (.int32 (runtimeWord functionTail))
  let f4:=setLocalFrame f3 4 (.int32 (runtimeWord parameters))
  have fields:=memory.fields state.toReadRuntimeState f rfl found
  have first:=anonymous_field_drop s f (runtimeWord (.cell address)) (runtimeWord tag) 0 10
    (by simp [nZeros,applyAnonymousFrame,f,applyAnonymousFrame]) fields.1
  have second:=binding_field_save s f (runtimeWord (.cell address)) (runtimeWord functionTail) 0 11 3
    (by simp [nZeros,applyAnonymousFrame,f,applyAnonymousFrame]) (by simp [nZeros,applyAnonymousFrame,f,applyAnonymousFrame]) fields.2
  have tailFields:=memory.fields state.toReadRuntimeState f3 rfl tailFound
  have third:=binding_field_save s f3 (runtimeWord functionTail) (runtimeWord parameters) 3 10 4
    (by simp [nZeros,applyAnonymousFrame,f,f3,setLocalFrame]) (by simp [nZeros,applyAnonymousFrame,f,f3,f,setLocalFrame,applyAnonymousFrame]) tailFields.1
  have finalFields:=memory.fields state.toReadRuntimeState f4 rfl tailFound
  have fourth:=anonymous_field_drop s f4 (runtimeWord functionTail) (runtimeWord savedBodyTail) 3 11
    (by simp [nZeros,applyAnonymousFrame,f,f4,f3,setLocalFrame]) finalFields.2
  have path:=((reduceTrans_append first (toEList (anonymousFields.drop 3))).trans
    (reduceTrans_append second (toEList (anonymousFields.drop 6)))).trans
    ((reduceTrans_append third (toEList (anonymousFields.drop 9))).trans fourth)
  simpa only [ReduceTrans,ReduceTuple,anonymousFields,toEList,List.map_cons,List.map_nil,List.cons_append,
    List.nil_append,List.append_assoc,List.drop_succ_cons,List.drop_zero,f,f3,f4,applyAnonymousFieldsFrame] using path

/-- Actual local4/1/2 reads supply the original parameters, arguments and environment. -/
theorem anonymous_binding_arguments (s : StoreRecord) (inst : Instance) (address : Nat)
    (arguments environment functionTail parameters : Ptr) :
    ReduceTrans (s,applyAnonymousFieldsFrame inst address arguments environment functionTail parameters,
      toEList anonymousBinding)
      (s,applyAnonymousFieldsFrame inst address arguments environment functionTail parameters,
        [const32 (runtimeWord parameters),const32 (runtimeWord arguments),const32 (runtimeWord environment),.basic (.call 14)]) := by
  let f:=applyAnonymousFieldsFrame inst address arguments environment functionTail parameters
  have h4 : f.locs[4]?=some (.int32 (runtimeWord parameters)) := by simp [nZeros,applyAnonymousFrame,f,applyAnonymousFieldsFrame,setLocalFrame]
  have h1 : f.locs[1]?=some (.int32 (runtimeWord arguments)) := by simp [nZeros,applyAnonymousFrame,f,applyAnonymousFieldsFrame,applyAnonymousFrame,setLocalFrame]
  have h2 : f.locs[2]?=some (.int32 (runtimeWord environment)) := by simp [nZeros,applyAnonymousFrame,f,applyAnonymousFieldsFrame,applyAnonymousFrame,setLocalFrame]
  have first : ReduceTuple (s,f,toEList anonymousBinding)
      (s,f,[const32 (runtimeWord parameters),.basic (.getLocal 1),.basic (.getLocal 2),.basic (.call 14)]) :=
    reduce_append (Reduce.getLocal h4) [.basic (.getLocal 1),.basic (.getLocal 2),.basic (.call 14)]
  have second : ReduceTuple (s,f,[const32 (runtimeWord parameters),.basic (.getLocal 1),.basic (.getLocal 2),.basic (.call 14)])
      (s,f,[const32 (runtimeWord parameters),const32 (runtimeWord arguments),.basic (.getLocal 2),.basic (.call 14)]) :=
    reduce_context (Reduce.getLocal h1) [const32 (runtimeWord parameters)] [.basic (.getLocal 2),.basic (.call 14)] rfl
  have third : ReduceTuple (s,f,[const32 (runtimeWord parameters),const32 (runtimeWord arguments),.basic (.getLocal 2),.basic (.call 14)])
      (s,f,[const32 (runtimeWord parameters),const32 (runtimeWord arguments),const32 (runtimeWord environment),.basic (.call 14)]) :=
    reduce_context (Reduce.getLocal h2) [const32 (runtimeWord parameters),const32 (runtimeWord arguments)] [.basic (.call 14)] rfl
  exact .tail (.tail (.tail .refl first) second) third

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.apply_anonymous_split
#print axioms SectorLisp.WasmBridge.RepairedReader.anonymous_body_split
#print axioms SectorLisp.WasmBridge.RepairedReader.apply_anonymous_select
#print axioms SectorLisp.WasmBridge.RepairedReader.apply_anonymous_call_prefix
#print axioms SectorLisp.WasmBridge.RepairedReader.anonymous_field_drop
#print axioms SectorLisp.WasmBridge.RepairedReader.anonymous_fields_correct
#print axioms SectorLisp.WasmBridge.RepairedReader.anonymous_binding_arguments
