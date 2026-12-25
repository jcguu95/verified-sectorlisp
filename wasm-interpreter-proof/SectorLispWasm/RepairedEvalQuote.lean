import SectorLispWasm.RepairedEvaluatorRuntime
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedEvalDynamicControl

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

def dynamicQuoteCheck : Wasm.Expr := [.getLocal 2,.const (.int32 12),.relop .i32 (.i .eq),
  .if_ (.result none) EvalCallBody.quoted []]
def dynamicAfterQuote : Wasm.Expr := dynamicRest.drop 4

theorem dynamic_quote_rest_exact : dynamicRest=dynamicQuoteCheck++dynamicAfterQuote := rfl

/-- Actual function-tag comparison selects QUOTE12. -/
theorem dynamic_quote_select (s : StoreRecord) (f : Frame)
    (saved : f.locs[2]?=some (.int32 12)) :
    ReduceTrans (s,f,toEList dynamicQuoteCheck)
      (s,f,[.basic (.block (.result none) EvalCallBody.quoted)]) := by
  let branch : AdministrativeInstruction:=.basic (.if_ (.result none) EvalCallBody.quoted [])
  have read : ReduceTuple (s,f,toEList dynamicQuoteCheck)
      (s,f,[const32 12,const32 12,.basic (.relop .i32 (.i .eq)),branch]) :=
    reduce_append (Reduce.getLocal saved) [const32 12,.basic (.relop .i32 (.i .eq)),branch]
  have compare : ReduceTuple (s,f,[const32 12,const32 12,.basic (.relop .i32 (.i .eq)),branch])
      (s,f,[const32 1,branch]) := by
    have equal : wasmBool (appRelop (.i .eq) (.int32 12) (.int32 12))=(1:I32) := by decide +kernel
    have step : Reduce s f [const32 12,const32 12,.basic (.relop .i32 (.i .eq))] s f
        [const32 (wasmBool (appRelop (.i .eq) (.int32 12) (.int32 12)))] :=
      .simple (ReduceSimple.relop (v1:=.int32 12) (v2:=.int32 12) (t:=.i32) (op:=.i .eq) rfl rfl rfl)
    rw [equal] at step
    exact reduce_append step [branch]
  have select : ReduceTuple (s,f,[const32 1,branch])
      (s,f,[.basic (.block (.result none) EvalCallBody.quoted)]) := .simple (.ifTrue (by decide))
  exact .tail (.tail (.tail .refl read) compare) select

/-- QUOTE performs hit2 and a complete actual car10 call, then exits both native labels. -/
theorem dynamic_quote_suffix (env : EvaluatorRuntime) (st : AssemblyLisp.EvalState) (fuel finish : Nat)
    (steps cache pending scratch hits : I32) (s : StoreRecord) (m : Memory) (caller : Frame)
    (b : HostBindings) (w : HostWorld) (p environment arguments value tail : Ptr)
    (state : EvaluatorState env st.data.next fuel finish steps cache pending scratch hits s m)
    (memory : EvalMemory st m) (found : AssemblyLisp.fetch st arguments=some (value,tail)) :
    ∃ actions, BrowserRun b actions
      ⟨s,caller,[.local 1 (dynamicFieldsFrame env.inst p environment (.atom 12) arguments)
        [.label 1 [] (toEList dynamicRest)]],w⟩
      ⟨s,caller,[const32 (runtimeWord value)],hitWorld w 2⟩ := by
  let f:=dynamicFieldsFrame env.inst p environment (.atom 12) arguments
  let rest:=toEList dynamicAfterQuote
  have select:=dynamic_quote_select s f (by simp [f,dynamicFieldsFrame,runtimeWord,SlispCompiler.pointerWord])
  have selected : ReduceTrans (s,caller,[.local 1 f [.label 1 [] (toEList dynamicRest)]])
      (s,caller,[.local 1 f [.label 1 [] ([.basic (.block (.result none) EvalCallBody.quoted)]++rest)]]) := by
    simpa only [ReduceTrans,ReduceTuple,dynamic_quote_rest_exact,toEList,List.map_append,rest] using
      reduceTrans_native_context (reduceTrans_append select rest) caller 1
  obtain ⟨preActions,pre,_⟩:=browser_run_of_reduceTrans selected b w
  have enter : ReduceTuple
      (s,caller,[.local 1 f [.label 1 [] ([.basic (.block (.result none) EvalCallBody.quoted)]++rest)]])
      (s,caller,[.local 1 f [.label 1 [] ([.label 0 [] (toEList EvalCallBody.quoted)]++rest)]]) :=
    Reduce.local (reduce_label_context (reduce_append
      (Reduce.block (tn:=[]) (tm:=[]) (vs:=[]) rfl rfl rfl) rest) 1)
  obtain ⟨hitActions,hit⟩:=browser_hit_call b s f w env.hitAddress 2 env.hitBinding
    (by rw [state.funcs]; exact env.hitClosure)
  have load : ReduceTuple (s,f,toEList [.getLocal 3,.call 10,.return_])
      (s,f,[const32 (runtimeWord arguments),.basic (.call 10),.basic .return_]) :=
    reduce_append (Reduce.getLocal (by simp [f,dynamicFieldsFrame])) [.basic (.call 10),.basic .return_]
  have fields:=memory.fields state.toReadRuntimeState f rfl found
  obtain ⟨fieldActions,fieldRun,_⟩:=browser_run_of_reduceTrans fields.1 b (hitWorld w 2)
  have body : BrowserRun b (hitActions++[.internal]++fieldActions)
      ⟨s,f,toEList EvalCallBody.quoted,w⟩
      ⟨s,f,[const32 (runtimeWord value),.basic .return_],hitWorld w 2⟩ := by
    have run:=browser_run_trans
      (BrowserRun.tail (browser_run_append hit (toEList [.getLocal 3,.call 10,.return_])) (.internal load))
      (browser_run_append fieldRun [.basic .return_])
    simpa only [EvalCallBody.quoted,toEList,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
      appendBrowserConfig,const32,hitWorld] using run
  have wrapped:=browser_run_native (browser_run_label
    (browser_run_append (browser_run_label body 0 []) rest) 1 []) caller 1
  exact ⟨_,BrowserRun.tail (browser_run_trans (BrowserRun.tail pre (.internal enter)) wrapped)
    (.internal (copy_atom_return s caller f (runtimeWord value) rest))⟩

/-- Complete native dynamic21 QUOTE: real global11 increment, two node field calls,
QUOTE tag/hit2, argument car10 and original caller return. No future execution is assumed.
This is the dynamic procedure, not yet the full eval22 entry composition. -/
theorem dynamic_quote_correct (env : EvaluatorRuntime) (st : AssemblyLisp.EvalState) (fuel finish : Nat)
    (steps cache pending scratch hits : I32) (s : StoreRecord) (m : Memory) (caller : Frame)
    (b : HostBindings) (w : HostWorld) (p environment arguments value tail : Ptr)
    (state : EvaluatorState env st.data.next fuel finish steps cache pending scratch hits s m)
    (memory : EvalMemory st m) (instanceEq : caller.inst=env.inst)
    (node : AssemblyLisp.fetch st p=some (.atom 12,arguments))
    (found : AssemblyLisp.fetch st arguments=some (value,tail)) :
    ∃ actions, BrowserRun b actions
      ⟨s,caller,[const32 (runtimeWord p),const32 (runtimeWord environment),.basic (.call 21)],w⟩
      ⟨writeGlobal s 11 {env.dynamicTemplate with val:=.int32 hits} (.int32 (hits+1)),caller,
        [const32 (runtimeWord value)],hitWorld w 2⟩ ∧
    EvaluatorState env st.data.next fuel finish steps cache pending scratch (hits+1)
      (writeGlobal s 11 {env.dynamicTemplate with val:=.int32 hits} (.int32 (hits+1))) m ∧
    ScanEffects w (hitWorld w 2) [] := by
  let s1:=writeGlobal s 11 {env.dynamicTemplate with val:=.int32 hits} (.int32 (hits+1))
  have entry:=dynamic_call_prefix env st fuel finish steps cache pending scratch hits s m caller
    p environment (.atom 12) arguments state memory instanceEq node
  obtain ⟨entryActions,entryRun,_⟩:=browser_run_of_reduceTrans entry b w
  obtain ⟨suffixActions,suffix⟩:=dynamic_quote_suffix env st fuel finish steps cache pending scratch (hits+1)
    s1 m caller b w p environment arguments value tail state.afterDynamic memory found
  exact ⟨entryActions++suffixActions,browser_run_trans entryRun suffix,state.afterDynamic,ScanEffects.hit w 2⟩

/-- The very same full-fetch premises supply the original unchanged-state QUOTE rule. -/
theorem dynamic_quote_source (effects : AssemblyLisp.PrimitiveEffects) {st : AssemblyLisp.EvalState}
    {address : Nat} {environment arguments value tail : Ptr}
    (node : AssemblyLisp.fetch st (.cell address)=some (.atom 12,arguments))
    (found : AssemblyLisp.fetch st arguments=some (value,tail)) :
    AssemblyLisp.Eval effects st (.cell address) environment st value [] := .quoted node found

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.dynamic_quote_rest_exact
#print axioms SectorLisp.WasmBridge.RepairedReader.dynamic_quote_select
#print axioms SectorLisp.WasmBridge.RepairedReader.dynamic_quote_suffix
#print axioms SectorLisp.WasmBridge.RepairedReader.dynamic_quote_correct
#print axioms SectorLisp.WasmBridge.RepairedReader.dynamic_quote_source
