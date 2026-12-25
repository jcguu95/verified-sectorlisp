import SectorLispWasm.RepairedEvaluatorRuntime
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedApplyPrintDispatch

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- The original resolve constructor selects every symbol above50, not only a
canonical function tag. Native atom representation still requires symbol<32768. -/
theorem builtin_resolve_tag {symbol : Nat}
    (source : AssemblyLisp.builtinKind symbol=.resolve) : 50<symbol := by
  by_cases high : 50<symbol
  · exact high
  · unfold AssemblyLisp.builtinKind at source
    simp only [high,ite_false] at source
    split at source <;> try cases source
    all_goals split at source <;> try cases source
    all_goals split at source <;> try cases source
    all_goals split at source <;> try cases source
    all_goals split at source <;> try cases source
    all_goals split at source <;> cases source

/-- Resolve returns before the unconditional argument field reads and remaining checks. -/
def applyAfterResolve : Wasm.Expr := EvalCallBody.apply.drop 9

theorem apply_resolve_split : EvalCallBody.apply=[.call 6]++
    localRelationCheck 0 32768 (.ge .u) EvalCallBody.anonymous++
    localRelationCheck 0 50 (.gt .u) EvalCallBody.resolve++applyAfterResolve := rfl

/-- Actual anonymous check and unsigned high-symbol resolve comparison. -/
theorem apply_resolve_select (s : StoreRecord) (f : Frame) (symbol : Nat)
    (function : f.locs[0]?=some (.int32 (runtimeWord (.atom symbol))))
    (encoded : Encodable (.atom symbol)) (kind : AssemblyLisp.builtinKind symbol=.resolve) :
    ReduceTrans (s,f,toEList (EvalCallBody.apply.drop 1))
      (s,f,[.basic (.block (.result none) EvalCallBody.resolve)]++toEList applyAfterResolve) := by
  have high:=builtin_resolve_tag kind
  have small : symbol<32768 := encoded
  have anonymousCondition : appRelop (.i (.ge .u)) (.int32 (runtimeWord (.atom symbol))) (.int32 32768)=false := by
    change (!decide ((runtimeWord (.atom symbol)).toNat<32768))=false
    rw [runtimeWord_toNat encoded]; simp [SlispCompiler.pointerWord,small]
  have resolveCondition : appRelop (.i (.gt .u)) (.int32 (runtimeWord (.atom symbol))) (.int32 50)=true := by
    change decide ((runtimeWord (.atom symbol)).toNat>50)=true
    rw [runtimeWord_toNat encoded]; simp [SlispCompiler.pointerWord,high]
  have anonymous:=local_relation_false s f 0 (runtimeWord (.atom symbol)) 32768 (.ge .u)
    EvalCallBody.anonymous function anonymousCondition
  have resolve:=local_relation_true s f 0 (runtimeWord (.atom symbol)) 50 (.gt .u)
    EvalCallBody.resolve function resolveCondition
  have path:=(reduceTrans_append anonymous (toEList
      (localRelationCheck 0 50 (.gt .u) EvalCallBody.resolve++applyAfterResolve))).trans
    (reduceTrans_append resolve (toEList applyAfterResolve))
  have code : EvalCallBody.apply.drop 1=localRelationCheck 0 32768 (.ge .u) EvalCallBody.anonymous++
      localRelationCheck 0 50 (.gt .u) EvalCallBody.resolve++applyAfterResolve := rfl
  simpa only [ReduceTrans,ReduceTuple,code,toEList,List.map_append,List.append_assoc] using path

def applyResolveFrame (inst : Instance) (symbol : Nat) (arguments environment : Ptr) : Frame :=
  {inst:=inst,locs:=[.int32 (runtimeWord (.atom symbol)),.int32 (runtimeWord arguments),
    .int32 (runtimeWord environment)]++nZeros [.i32,.i32,.i32,.i32,.i32,.i32,.i32]}

/-- Complete actual native19 invocation/tick and resolve selection to the original
branch block. No Assoc/recursive Apply run or successor is assumed. -/
theorem apply_resolve_call_prefix (env : EvaluatorRuntime) (semantic : AssemblyLisp.EvalState)
    (fuel finish : Nat) (steps cache pending scratch hits : I32) (s : StoreRecord) (m : Memory)
    (caller : Frame) (b : HostBindings) (w : HostWorld) (symbol : Nat) (arguments environment : Ptr)
    (state : EvaluatorState env semantic.data.next fuel finish steps cache pending scratch hits s m)
    (positive : 0<fuel) (instanceEq : caller.inst=env.inst)
    (encoded : Encodable (.atom symbol)) (kind : AssemblyLisp.builtinKind symbol=.resolve) :
    ∃ actions, BrowserRun b actions
      ⟨s,caller,[const32 (runtimeWord (.atom symbol)),const32 (runtimeWord arguments),
        const32 (runtimeWord environment),.basic (.call 19)],w⟩
      ⟨scanTickStore env.toScanRuntime s fuel steps,caller,
        [.local 1 (applyResolveFrame env.inst symbol arguments environment)
          [.label 1 [] ([.basic (.block (.result none) EvalCallBody.resolve)]++toEList applyAfterResolve)]],w⟩ := by
  let f:=applyResolveFrame env.inst symbol arguments environment
  let s1:=scanTickStore env.toScanRuntime s fuel steps
  have native:=read_native_tick_entry state.toReadRuntimeState positive caller instanceEq 19 env.applyAddress
    [.i32,.i32,.i32] [.i32,.i32,.i32,.i32,.i32,.i32,.i32]
    [.int32 (runtimeWord (.atom symbol)),.int32 (runtimeWord arguments),.int32 (runtimeWord environment)]
    (EvalCallBody.apply.drop 1) env.applyBinding env.applyClosure rfl
  have entered : ReduceTrans
      (s,caller,[const32 (runtimeWord (.atom symbol)),const32 (runtimeWord arguments),
        const32 (runtimeWord environment),.basic (.call 19)])
      (s1,caller,[.local 1 f [.label 1 [] (toEList (EvalCallBody.apply.drop 1))]]) := by
    simpa only [s1,f,applyResolveFrame,vToEList,List.map_cons,List.map_nil,List.cons_append,List.nil_append,const32] using native
  have selected:=apply_resolve_select s1 f symbol (by simp [f,applyResolveFrame]) encoded kind
  obtain ⟨actions,run,_⟩:=browser_run_of_reduceTrans
    (entered.trans (reduceTrans_native_context selected caller 1)) b w
  exact ⟨actions,run⟩

/-- The real local0/local2 reads prepare native Assoc13 arguments. -/
theorem resolve_lookup_arguments (s : StoreRecord) (f : Frame) (symbol : Nat) (environment : Ptr)
    (function : f.locs[0]?=some (.int32 (runtimeWord (.atom symbol))))
    (savedEnvironment : f.locs[2]?=some (.int32 (runtimeWord environment))) :
    ReduceTrans (s,f,toEList [.getLocal 0,.getLocal 2])
      (s,f,[const32 (runtimeWord (.atom symbol)),const32 (runtimeWord environment)]) := by
  have first : ReduceTuple (s,f,toEList [.getLocal 0,.getLocal 2])
      (s,f,[const32 (runtimeWord (.atom symbol)),.basic (.getLocal 2)]) :=
    reduce_append (Reduce.getLocal function) [.basic (.getLocal 2)]
  have second : ReduceTuple (s,f,[const32 (runtimeWord (.atom symbol)),.basic (.getLocal 2)])
      (s,f,[const32 (runtimeWord (.atom symbol)),const32 (runtimeWord environment)]) :=
    reduce_context (Reduce.getLocal savedEnvironment) [const32 (runtimeWord (.atom symbol))] [] rfl
  exact .tail (.tail .refl first) second

/-- The resolved result remains on the operand stack before actual local1/local2
reads prepare the recursive Apply19 call. Original argument locals are retained. -/
theorem resolve_apply_arguments (s : StoreRecord) (f : Frame) (resolved arguments environment : Ptr)
    (savedArguments : f.locs[1]?=some (.int32 (runtimeWord arguments)))
    (savedEnvironment : f.locs[2]?=some (.int32 (runtimeWord environment))) :
    ReduceTrans (s,f,[const32 (runtimeWord resolved)]++toEList [.getLocal 1,.getLocal 2])
      (s,f,[const32 (runtimeWord resolved),const32 (runtimeWord arguments),const32 (runtimeWord environment)]) := by
  have first : ReduceTuple (s,f,[const32 (runtimeWord resolved)]++toEList [.getLocal 1,.getLocal 2])
      (s,f,[const32 (runtimeWord resolved),const32 (runtimeWord arguments),.basic (.getLocal 2)]) :=
    reduce_context (Reduce.getLocal savedArguments) [const32 (runtimeWord resolved)] [.basic (.getLocal 2)] rfl
  have second : ReduceTuple (s,f,[const32 (runtimeWord resolved),const32 (runtimeWord arguments),.basic (.getLocal 2)])
      (s,f,[const32 (runtimeWord resolved),const32 (runtimeWord arguments),const32 (runtimeWord environment)]) :=
    reduce_context (Reduce.getLocal savedEnvironment) [const32 (runtimeWord resolved),const32 (runtimeWord arguments)] [] rfl
  exact .tail (.tail .refl first) second

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.builtin_resolve_tag
#print axioms SectorLisp.WasmBridge.RepairedReader.apply_resolve_split
#print axioms SectorLisp.WasmBridge.RepairedReader.apply_resolve_select
#print axioms SectorLisp.WasmBridge.RepairedReader.apply_resolve_call_prefix
#print axioms SectorLisp.WasmBridge.RepairedReader.resolve_lookup_arguments
#print axioms SectorLisp.WasmBridge.RepairedReader.resolve_apply_arguments
