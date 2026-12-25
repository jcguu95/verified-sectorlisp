import SectorLispWasm.RepairedEvaluatorRuntime
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedEvconPrefix

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

def evconRefetch : Wasm.Expr := [.getLocal 0,.call 10,.setLocal 2,.getLocal 0,.call 11,.setLocal 5]
def evconSelect : Wasm.Expr := [.getLocal 4,.testop .i32 .eqz,.if_ (.result none) EvalCallBody.evconSkipped []]
def evconSelected : Wasm.Expr := [.const (.int32 7),.call 3,.getLocal 2,.call 11,.call 10,.getLocal 1,.call 22]
def evconPredicateFrame (inst : Instance) (clauses environment oldClause test predicate : Ptr) : Frame :=
  {inst:=inst,locs:=[.int32 (runtimeWord clauses),.int32 (runtimeWord environment),.int32 (runtimeWord oldClause),
    .int32 (runtimeWord test),.int32 (runtimeWord predicate),.int32 0]}
def evconRefetchFrame (inst : Instance) (clauses environment clause test predicate tail : Ptr) : Frame :=
  {inst:=inst,locs:=[.int32 (runtimeWord clauses),.int32 (runtimeWord environment),.int32 (runtimeWord clause),
    .int32 (runtimeWord test),.int32 (runtimeWord predicate),.int32 (runtimeWord tail)]}

theorem evcon_after_test_exact : evconAfterTest=[.setLocal 4]++evconRefetch++evconSelect++evconSelected := rfl

/-- The actual predicate return is saved before re-reading the clause list. -/
theorem evcon_save_predicate (s : StoreRecord) (f : Frame) (predicate : I32) (room : 4<f.locs.length) :
    ReduceTuple (s,f,[const32 predicate,.basic (.setLocal 4)])
      (s,setLocalFrame f 4 (.int32 predicate),[]) := Reduce.setLocal rfl room rfl

/-- Both actual post-predicate field calls use the CURRENT source/machine state.
The old clause is overwritten, and the current tail is saved in local5. -/
theorem evcon_refetch_correct (env : EvaluatorRuntime) (st : AssemblyLisp.EvalState) (fuel finish : Nat)
    (steps cache pending scratch hits : I32) (s : StoreRecord) (m : Memory)
    (clauses environment oldClause test predicate clause tail : Ptr)
    (state : EvaluatorState env st.data.next fuel finish steps cache pending scratch hits s m)
    (memory : EvalMemory st m) (found : AssemblyLisp.fetch st clauses=some (clause,tail)) :
    ReduceTrans (s,evconPredicateFrame env.inst clauses environment oldClause test predicate,toEList evconRefetch)
      (s,evconRefetchFrame env.inst clauses environment clause test predicate tail,[]) := by
  let f:=evconPredicateFrame env.inst clauses environment oldClause test predicate
  let f2:=setLocalFrame f 2 (.int32 (runtimeWord clause))
  have fields:=memory.fields state.toReadRuntimeState f rfl found
  have car:=binding_field_save s f (runtimeWord clauses) (runtimeWord clause) 0 10 2
    (by simp [f,evconPredicateFrame]) (by simp [f,evconPredicateFrame]) fields.1
  have fields2:=memory.fields state.toReadRuntimeState f2 rfl found
  have cdr:=binding_field_save s f2 (runtimeWord clauses) (runtimeWord tail) 0 11 5
    (by simp [f2,f,setLocalFrame,evconPredicateFrame]) (by simp [f2,f,setLocalFrame,evconPredicateFrame]) fields2.2
  have run:=(reduceTrans_append car (toEList [.getLocal 0,.call 11,.setLocal 5])).trans cdr
  simpa only [ReduceTrans,ReduceTuple,evconRefetch,toEList,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
    f2,f,setLocalFrame,evconPredicateFrame,evconRefetchFrame,List.set_cons_zero,List.set_cons_succ] using run

/-- The successful predicate path executes the actual empty skipped-clause branch. -/
theorem evcon_predicate_nonzero (s : StoreRecord) (f : Frame) (predicate : I32)
    (saved : f.locs[4]?=some (.int32 predicate)) (nonzero : predicate≠0) :
    ReduceTrans (s,f,toEList evconSelect) (s,f,[]) := by
  let branch : AdministrativeInstruction:=.basic (.if_ (.result none) EvalCallBody.evconSkipped [])
  have read : ReduceTuple (s,f,toEList evconSelect)
      (s,f,[const32 predicate,.basic (.testop .i32 .eqz),branch]) :=
    reduce_append (Reduce.getLocal saved) [.basic (.testop .i32 .eqz),branch]
  have zero : wasmBool (Int.ieqz predicate)=0 := by
    simp [Int.ieqz,Int.ieq,Int.zero,wasmBool]; exact Ne.symm nonzero
  have test : ReduceTuple (s,f,[const32 predicate,.basic (.testop .i32 .eqz),branch]) (s,f,[const32 0,branch]) := by
    simpa only [ReduceTuple,const32,zero,List.cons_append,List.nil_append] using
      reduce_append (Reduce.simple (ReduceSimple.testopI32 (c:=predicate))) [branch]
  have select : ReduceTuple (s,f,[const32 0,branch]) (s,f,[.basic (.block (.result none) [])]) := .simple (.ifFalse rfl)
  have selected : ReduceTrans (s,f,toEList evconSelect) (s,f,[.basic (.block (.result none) [])]) :=
    .tail (.tail (.tail .refl read) test) select
  exact selected.trans (void_block_execution (.refl : ReduceTrans (s,f,toEList []) (s,f,[])))

/-- After the current-clause refetch, real cdr11 and car10 recover the selected body.
Hit7 and the actual tail eval22 argument order are constructed, without a child run. -/
theorem evcon_selected_body_prefix (env : EvaluatorRuntime) (st : AssemblyLisp.EvalState) (fuel finish : Nat)
    (steps cache pending scratch hits : I32) (s : StoreRecord) (m : Memory) (b : HostBindings) (w : HostWorld)
    (clauses environment clause test predicate tail ignored bodyTail body bodyRest : Ptr)
    (state : EvaluatorState env st.data.next fuel finish steps cache pending scratch hits s m)
    (memory : EvalMemory st m) (found : AssemblyLisp.fetch st clause=some (ignored,bodyTail))
    (bodyFound : AssemblyLisp.fetch st bodyTail=some (body,bodyRest)) :
    ∃ actions, BrowserRun b actions
      ⟨s,evconRefetchFrame env.inst clauses environment clause test predicate tail,toEList evconSelected,w⟩
      ⟨s,evconRefetchFrame env.inst clauses environment clause test predicate tail,
        [const32 (runtimeWord body),const32 (runtimeWord environment),.basic (.call 22)],hitWorld w 7⟩ := by
  let f:=evconRefetchFrame env.inst clauses environment clause test predicate tail
  obtain ⟨hitActions,hit⟩:=browser_hit_call b s f w env.hitAddress 7 env.hitBinding (by rw [state.funcs]; exact env.hitClosure)
  have loadClause : ReduceTuple (s,f,toEList [.getLocal 2,.call 11,.call 10,.getLocal 1,.call 22])
      (s,f,[const32 (runtimeWord clause),.basic (.call 11),.basic (.call 10),.basic (.getLocal 1),.basic (.call 22)]) :=
    reduce_append (Reduce.getLocal (by simp [f,evconRefetchFrame])) [.basic (.call 11),.basic (.call 10),.basic (.getLocal 1),.basic (.call 22)]
  have fields:=memory.fields state.toReadRuntimeState f rfl found
  have fields2:=memory.fields state.toReadRuntimeState f rfl bodyFound
  have loadEnvironment : ReduceTuple (s,f,[const32 (runtimeWord body),.basic (.getLocal 1),.basic (.call 22)])
      (s,f,[const32 (runtimeWord body),const32 (runtimeWord environment),.basic (.call 22)]) :=
    reduce_context (Reduce.getLocal (by simp [f,evconRefetchFrame])) [const32 (runtimeWord body)] [.basic (.call 22)] rfl
  have run:=((FromMathlib.Relation.ReflTransGen.tail .refl loadClause).trans
    (reduceTrans_append fields.2 [.basic (.call 10),.basic (.getLocal 1),.basic (.call 22)])).trans
    (reduceTrans_append fields2.1 [.basic (.getLocal 1),.basic (.call 22)])
  obtain ⟨fieldActions,fieldRun,_⟩:=browser_run_of_reduceTrans (run.tail loadEnvironment) b (hitWorld w 7)
  have full:=browser_run_trans (browser_run_append hit (toEList [.getLocal 2,.call 11,.call 10,.getLocal 1,.call 22])) fieldRun
  refine ⟨hitActions++fieldActions,?_⟩
  simpa only [evconSelected,toEList,List.map_cons,List.map_nil,List.cons_append,List.nil_append,appendBrowserConfig,const32,hitWorld] using full

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.evcon_after_test_exact
#print axioms SectorLisp.WasmBridge.RepairedReader.evcon_save_predicate
#print axioms SectorLisp.WasmBridge.RepairedReader.evcon_refetch_correct
#print axioms SectorLisp.WasmBridge.RepairedReader.evcon_predicate_nonzero
#print axioms SectorLisp.WasmBridge.RepairedReader.evcon_selected_body_prefix
