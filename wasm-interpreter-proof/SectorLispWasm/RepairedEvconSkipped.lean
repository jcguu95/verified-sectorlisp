import SectorLispWasm.RepairedEvaluatorRuntime
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedEvconRefetch

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- Actual NIL predicate selects the skipped-clause early-return block. -/
theorem evcon_nil_predicate_select (s : StoreRecord) (f : Frame)
    (saved : f.locs[4]?=some (.int32 0)) :
    ReduceTrans (s,f,toEList evconSelect)
      (s,f,[.basic (.block (.result none) EvalCallBody.evconSkipped)]) := by
  let branch : AdministrativeInstruction:=.basic (.if_ (.result none) EvalCallBody.evconSkipped [])
  have read : ReduceTuple (s,f,toEList evconSelect)
      (s,f,[const32 0,.basic (.testop .i32 .eqz),branch]) :=
    reduce_append (Reduce.getLocal saved) [.basic (.testop .i32 .eqz),branch]
  have test : ReduceTuple (s,f,[const32 0,.basic (.testop .i32 .eqz),branch]) (s,f,[const32 1,branch]) := by
    have zero : wasmBool (Int.ieqz (0:I32))=(1:I32) := by decide +kernel
    have step : Reduce s f [const32 0,.basic (.testop .i32 .eqz)] s f [const32 1] := by
      simpa only [const32,zero] using (Reduce.simple (ReduceSimple.testopI32 (c:=0)) : Reduce s f _ s f _)
    exact reduce_append step [branch]
  have select : ReduceTuple (s,f,[const32 1,branch])
      (s,f,[.basic (.block (.result none) EvalCallBody.evconSkipped)]) := .simple (.ifTrue (by decide))
  exact .tail (.tail (.tail .refl read) test) select

/-- After the current source tail has been re-fetched, the skipped branch performs hit8
and loads the real recursive Evcon18 arguments followed by early return. Child execution
is not assumed here and remains a duty of the full source induction. -/
theorem evcon_skipped_call_prefix (env : EvaluatorRuntime) (s : StoreRecord) (caller : Frame)
    (b : HostBindings) (w : HostWorld) (clauses environment clause test tail : Ptr)
    (funcs : s.funcs=env.funcs) :
    ∃ actions, BrowserRun b actions
      ⟨s,caller,[.local 1 (evconRefetchFrame env.inst clauses environment clause test (.atom 0) tail)
        [.label 1 [] (toEList (evconSelect++evconSelected))]],w⟩
      ⟨s,caller,[.local 1 (evconRefetchFrame env.inst clauses environment clause test (.atom 0) tail)
        [.label 1 [] ([.label 0 [] [const32 (runtimeWord tail),const32 (runtimeWord environment),
          .basic (.call 18),.basic .return_]]++toEList evconSelected)]],hitWorld w 8⟩ := by
  let f:=evconRefetchFrame env.inst clauses environment clause test (.atom 0) tail
  let rest:=toEList evconSelected
  have select:=evcon_nil_predicate_select s f (by simp [f,evconRefetchFrame,runtimeWord,SlispCompiler.pointerWord])
  have selected : ReduceTrans (s,caller,[.local 1 f [.label 1 [] (toEList (evconSelect++evconSelected))]])
      (s,caller,[.local 1 f [.label 1 [] ([.basic (.block (.result none) EvalCallBody.evconSkipped)]++rest)]]) := by
    simpa only [ReduceTrans,ReduceTuple,toEList,List.map_append,rest] using
      reduceTrans_native_context (reduceTrans_append select rest) caller 1
  obtain ⟨selectActions,selectRun,_⟩:=browser_run_of_reduceTrans selected b w
  have enter : ReduceTuple
      (s,caller,[.local 1 f [.label 1 [] ([.basic (.block (.result none) EvalCallBody.evconSkipped)]++rest)]])
      (s,caller,[.local 1 f [.label 1 [] ([.label 0 [] (toEList EvalCallBody.evconSkipped)]++rest)]]) :=
    Reduce.local (reduce_label_context (reduce_append (Reduce.block (tn:=[]) (tm:=[]) (vs:=[]) rfl rfl rfl) rest) 1)
  obtain ⟨hitActions,hit⟩:=browser_hit_call b s f w env.hitAddress 8 env.hitBinding (by rw [funcs]; exact env.hitClosure)
  have loadTail : ReduceTuple (s,f,toEList [.getLocal 5,.getLocal 1,.call 18,.return_])
      (s,f,[const32 (runtimeWord tail),.basic (.getLocal 1),.basic (.call 18),.basic .return_]) :=
    reduce_append (Reduce.getLocal (by simp [f,evconRefetchFrame])) [.basic (.getLocal 1),.basic (.call 18),.basic .return_]
  have loadEnv : ReduceTuple (s,f,[const32 (runtimeWord tail),.basic (.getLocal 1),.basic (.call 18),.basic .return_])
      (s,f,[const32 (runtimeWord tail),const32 (runtimeWord environment),.basic (.call 18),.basic .return_]) :=
    reduce_context (Reduce.getLocal (by simp [f,evconRefetchFrame])) [const32 (runtimeWord tail)] [.basic (.call 18),.basic .return_] rfl
  have body : BrowserRun b (hitActions++[.internal,.internal]) ⟨s,f,toEList EvalCallBody.evconSkipped,w⟩
      ⟨s,f,[const32 (runtimeWord tail),const32 (runtimeWord environment),.basic (.call 18),.basic .return_],hitWorld w 8⟩ := by
    simpa only [EvalCallBody.evconSkipped,toEList,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
      appendBrowserConfig,const32,hitWorld,List.append_assoc] using BrowserRun.tail
      (BrowserRun.tail (browser_run_append hit (toEList [.getLocal 5,.getLocal 1,.call 18,.return_])) (.internal loadTail)) (.internal loadEnv)
  exact ⟨_,browser_run_trans (BrowserRun.tail selectRun (.internal enter))
    (browser_run_native (browser_run_label (browser_run_append (browser_run_label body 0 []) rest) 1 []) caller 1)⟩

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.evcon_nil_predicate_select
#print axioms SectorLisp.WasmBridge.RepairedReader.evcon_skipped_call_prefix
