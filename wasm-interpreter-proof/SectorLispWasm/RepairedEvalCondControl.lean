import SectorLispWasm.RepairedEvaluatorRuntime
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedEvalQuoteCorrect

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

def dynamicCondCheck : Wasm.Expr := [.getLocal 2,.const (.int32 18),.relop .i32 (.i .eq),
  .if_ (.result none) EvalCallBody.conditional []]
def dynamicAfterCond : Wasm.Expr := dynamicAfterQuote.drop 4

theorem dynamic_cond_rest_exact : dynamicAfterQuote=dynamicCondCheck++dynamicAfterCond := rfl

/-- With COND18 saved, the actual preceding QUOTE12 comparison executes the empty branch. -/
theorem dynamic_cond_quote_skip (s : StoreRecord) (f : Frame)
    (saved : f.locs[2]?=some (.int32 18)) :
    ReduceTrans (s,f,toEList dynamicQuoteCheck) (s,f,[]) := by
  let branch : AdministrativeInstruction:=.basic (.if_ (.result none) EvalCallBody.quoted [])
  have read : ReduceTuple (s,f,toEList dynamicQuoteCheck)
      (s,f,[const32 18,const32 12,.basic (.relop .i32 (.i .eq)),branch]) :=
    reduce_append (Reduce.getLocal saved) [const32 12,.basic (.relop .i32 (.i .eq)),branch]
  have compare : ReduceTuple (s,f,[const32 18,const32 12,.basic (.relop .i32 (.i .eq)),branch])
      (s,f,[const32 0,branch]) := by
    have unequal : wasmBool (appRelop (.i .eq) (.int32 18) (.int32 12))=(0:I32) := by decide +kernel
    have step : Reduce s f [const32 18,const32 12,.basic (.relop .i32 (.i .eq))] s f
        [const32 (wasmBool (appRelop (.i .eq) (.int32 18) (.int32 12)))] :=
      .simple (ReduceSimple.relop (v1:=.int32 18) (v2:=.int32 12) (t:=.i32) (op:=.i .eq) rfl rfl rfl)
    rw [unequal] at step
    exact reduce_append step [branch]
  have select : ReduceTuple (s,f,[const32 0,branch]) (s,f,[.basic (.block (.result none) [])]) := .simple (.ifFalse rfl)
  have selected : ReduceTrans (s,f,toEList dynamicQuoteCheck) (s,f,[.basic (.block (.result none) [])]) :=
    .tail (.tail (.tail .refl read) compare) select
  exact selected.trans (void_block_execution (.refl : ReduceTrans (s,f,toEList []) (s,f,[])))

/-- The actual COND18 equality test selects the tail-transfer branch. -/
theorem dynamic_cond_select (s : StoreRecord) (f : Frame)
    (saved : f.locs[2]?=some (.int32 18)) :
    ReduceTrans (s,f,toEList dynamicCondCheck)
      (s,f,[.basic (.block (.result none) EvalCallBody.conditional)]) := by
  let branch : AdministrativeInstruction:=.basic (.if_ (.result none) EvalCallBody.conditional [])
  have read : ReduceTuple (s,f,toEList dynamicCondCheck)
      (s,f,[const32 18,const32 18,.basic (.relop .i32 (.i .eq)),branch]) :=
    reduce_append (Reduce.getLocal saved) [const32 18,.basic (.relop .i32 (.i .eq)),branch]
  have compare : ReduceTuple (s,f,[const32 18,const32 18,.basic (.relop .i32 (.i .eq)),branch])
      (s,f,[const32 1,branch]) := by
    have equal : wasmBool (appRelop (.i .eq) (.int32 18) (.int32 18))=(1:I32) := by decide +kernel
    have step : Reduce s f [const32 18,const32 18,.basic (.relop .i32 (.i .eq))] s f
        [const32 (wasmBool (appRelop (.i .eq) (.int32 18) (.int32 18)))] :=
      .simple (ReduceSimple.relop (v1:=.int32 18) (v2:=.int32 18) (t:=.i32) (op:=.i .eq) rfl rfl rfl)
    rw [equal] at step
    exact reduce_append step [branch]
  have select : ReduceTuple (s,f,[const32 1,branch])
      (s,f,[.basic (.block (.result none) EvalCallBody.conditional)]) := .simple (.ifTrue (by decide))
  exact .tail (.tail (.tail .refl read) compare) select

/-- Actual dynamic COND prefix reaches the real evcon18 call with saved clauses/environment.
No evcon successor execution is assumed; its correctness remains a separate duty. -/
theorem dynamic_cond_suffix_prefix (env : EvaluatorRuntime) (s : StoreRecord) (caller : Frame)
    (b : HostBindings) (w : HostWorld) (p environment clauses : Ptr) (funcs : s.funcs=env.funcs) :
    ∃ actions, BrowserRun b actions
      ⟨s,caller,[.local 1 (dynamicFieldsFrame env.inst p environment (.atom 18) clauses)
        [.label 1 [] (toEList dynamicRest)]],w⟩
      ⟨s,caller,[.local 1 (dynamicFieldsFrame env.inst p environment (.atom 18) clauses)
        [.label 1 [] ([.label 0 [] [const32 (runtimeWord clauses),const32 (runtimeWord environment),
          .basic (.call 18),.basic .return_]]++toEList dynamicAfterCond)]],hitWorld w 3⟩ := by
  let f:=dynamicFieldsFrame env.inst p environment (.atom 18) clauses
  let rest:=toEList dynamicAfterCond
  have saved : f.locs[2]?=some (.int32 18) := by simp [f,dynamicFieldsFrame,runtimeWord,SlispCompiler.pointerWord]
  have skip:=dynamic_cond_quote_skip s f saved
  have select:=dynamic_cond_select s f saved
  have selected : ReduceTrans (s,caller,[.local 1 f [.label 1 [] (toEList dynamicRest)]])
      (s,caller,[.local 1 f [.label 1 [] ([.basic (.block (.result none) EvalCallBody.conditional)]++rest)]]) := by
    have run:=(reduceTrans_append skip (toEList dynamicAfterQuote)).trans (reduceTrans_append select rest)
    simpa only [ReduceTrans,ReduceTuple,dynamic_quote_rest_exact,dynamic_cond_rest_exact,toEList,
      List.map_append,List.nil_append,rest] using reduceTrans_native_context run caller 1
  obtain ⟨selectActions,selectRun,_⟩:=browser_run_of_reduceTrans selected b w
  have enter : ReduceTuple
      (s,caller,[.local 1 f [.label 1 [] ([.basic (.block (.result none) EvalCallBody.conditional)]++rest)]])
      (s,caller,[.local 1 f [.label 1 [] ([.label 0 [] (toEList EvalCallBody.conditional)]++rest)]]) :=
    Reduce.local (reduce_label_context (reduce_append (Reduce.block (tn:=[]) (tm:=[]) (vs:=[]) rfl rfl rfl) rest) 1)
  obtain ⟨hitActions,hit⟩:=browser_hit_call b s f w env.hitAddress 3 env.hitBinding (by rw [funcs]; exact env.hitClosure)
  have loadClauses : ReduceTuple (s,f,toEList [.getLocal 3,.getLocal 1,.call 18,.return_])
      (s,f,[const32 (runtimeWord clauses),.basic (.getLocal 1),.basic (.call 18),.basic .return_]) :=
    reduce_append (Reduce.getLocal (by simp [f,dynamicFieldsFrame])) [.basic (.getLocal 1),.basic (.call 18),.basic .return_]
  have loadEnv : ReduceTuple
      (s,f,[const32 (runtimeWord clauses),.basic (.getLocal 1),.basic (.call 18),.basic .return_])
      (s,f,[const32 (runtimeWord clauses),const32 (runtimeWord environment),.basic (.call 18),.basic .return_]) :=
    reduce_context (Reduce.getLocal (by simp [f,dynamicFieldsFrame])) [const32 (runtimeWord clauses)] [.basic (.call 18),.basic .return_] rfl
  have body : BrowserRun b (hitActions++[.internal,.internal]) ⟨s,f,toEList EvalCallBody.conditional,w⟩
      ⟨s,f,[const32 (runtimeWord clauses),const32 (runtimeWord environment),.basic (.call 18),.basic .return_],hitWorld w 3⟩ := by
    simpa only [EvalCallBody.conditional,toEList,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
      appendBrowserConfig,const32,hitWorld,List.append_assoc] using BrowserRun.tail
      (BrowserRun.tail (browser_run_append hit (toEList [.getLocal 3,.getLocal 1,.call 18,.return_])) (.internal loadClauses)) (.internal loadEnv)
  have wrapped:=browser_run_native (browser_run_label (browser_run_append (browser_run_label body 0 []) rest) 1 []) caller 1
  exact ⟨_,browser_run_trans (BrowserRun.tail selectRun (.internal enter)) wrapped⟩

/-- Complete call21 entry, real dynamic counter update and COND transfer prefix. -/
theorem dynamic_cond_call_prefix (env : EvaluatorRuntime) (st : AssemblyLisp.EvalState) (fuel finish : Nat)
    (steps cache pending scratch hits : I32) (s : StoreRecord) (m : Memory) (caller : Frame)
    (b : HostBindings) (w : HostWorld) (p environment clauses : Ptr)
    (state : EvaluatorState env st.data.next fuel finish steps cache pending scratch hits s m)
    (memory : EvalMemory st m) (instanceEq : caller.inst=env.inst)
    (node : AssemblyLisp.fetch st p=some (.atom 18,clauses)) :
    ∃ actions, BrowserRun b actions
      ⟨s,caller,[const32 (runtimeWord p),const32 (runtimeWord environment),.basic (.call 21)],w⟩
      ⟨writeGlobal s 11 {env.dynamicTemplate with val:=.int32 hits} (.int32 (hits+1)),caller,
        [.local 1 (dynamicFieldsFrame env.inst p environment (.atom 18) clauses)
          [.label 1 [] ([.label 0 [] [const32 (runtimeWord clauses),const32 (runtimeWord environment),
            .basic (.call 18),.basic .return_]]++toEList dynamicAfterCond)]],hitWorld w 3⟩ := by
  let s1:=writeGlobal s 11 {env.dynamicTemplate with val:=.int32 hits} (.int32 (hits+1))
  have entry:=dynamic_call_prefix env st fuel finish steps cache pending scratch hits s m caller
    p environment (.atom 18) clauses state memory instanceEq node
  obtain ⟨entryActions,entryRun,_⟩:=browser_run_of_reduceTrans entry b w
  obtain ⟨suffixActions,suffix⟩:=dynamic_cond_suffix_prefix env s1 caller b w p environment clauses state.afterDynamic.funcs
  exact ⟨entryActions++suffixActions,browser_run_trans entryRun suffix⟩

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.dynamic_cond_rest_exact
#print axioms SectorLisp.WasmBridge.RepairedReader.dynamic_cond_quote_skip
#print axioms SectorLisp.WasmBridge.RepairedReader.dynamic_cond_select
#print axioms SectorLisp.WasmBridge.RepairedReader.dynamic_cond_suffix_prefix
#print axioms SectorLisp.WasmBridge.RepairedReader.dynamic_cond_call_prefix
