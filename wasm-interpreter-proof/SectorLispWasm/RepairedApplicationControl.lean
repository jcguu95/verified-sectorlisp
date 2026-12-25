import SectorLispWasm.RepairedEvaluatorRuntime
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedEvaluationConditional

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

def applicationSaveMark : Wasm.Expr := [.getGlobal 1,.setLocal 3]
def applicationEvlisCall : Wasm.Expr := [.getLocal 1,.getLocal 2,.call 17]
def applicationApplyCall : Wasm.Expr := [.getLocal 0,.getLocal 4,.getLocal 2,.call 19]
def applicationCollectCall : Wasm.Expr := [.getLocal 3,.getLocal 5,.call 16]
def applicationAfterEvlis : Wasm.Expr := [.setLocal 4]++applicationApplyCall++[.setLocal 5]++applicationCollectCall

def applicationEntryFrame (inst : Instance) (function arguments environment : Ptr) : Frame :=
  {inst:=inst,locs:=[.int32 (runtimeWord function),.int32 (runtimeWord arguments),.int32 (runtimeWord environment),
    .int32 0,.int32 0,.int32 0]}
def applicationSavedFrame (inst : Instance) (function arguments environment : Ptr) (mark : Nat) : Frame :=
  setLocalFrame (applicationEntryFrame inst function arguments environment) 3 (.int32 (BitVec.ofNat 32 mark))
def applicationValuesFrame (inst : Instance) (function arguments environment : Ptr) (mark : Nat) (values : Ptr) : Frame :=
  setLocalFrame (applicationSavedFrame inst function arguments environment mark) 4 (.int32 (runtimeWord values))

theorem application_body_split : EvalCallBody.application=[.const (.int32 4),.call 3]++
    applicationSaveMark++applicationEvlisCall++applicationAfterEvlis := rfl

/-- Save the ACTUAL initial heap frontier before any child evaluation. -/
theorem application_save_mark (env : EvaluatorRuntime) (s : StoreRecord)
    (function arguments environment : Ptr) (mark : Nat)
    (count : s.globals[1]?=some {env.countTemplate with val:=.int32 (BitVec.ofNat 32 mark)}) :
    ReduceTrans (s,applicationEntryFrame env.inst function arguments environment,toEList applicationSaveMark)
      (s,applicationSavedFrame env.inst function arguments environment mark,[]) := by
  let f:=applicationEntryFrame env.inst function arguments environment
  have read : ReduceTuple (s,f,toEList applicationSaveMark)
      (s,f,[const32 (BitVec.ofNat 32 mark),.basic (.setLocal 3)]) := by
    simpa only [applicationSaveMark,toEList,List.map_cons,List.map_nil,ReduceTuple,const32,List.cons_append,List.nil_append]
      using reduce_append (global_read_step s f 1 1 _ env.countBinding count) [.basic (.setLocal 3)]
  have saved : ReduceTuple (s,f,[const32 (BitVec.ofNat 32 mark),.basic (.setLocal 3)])
      (s,applicationSavedFrame env.inst function arguments environment mark,[]) :=
    Reduce.setLocal rfl (by simp [f,applicationEntryFrame]) rfl
  exact .tail (.tail .refl read) saved

/-- Actual native20 entry, hit4, initial frontier save and first Evlis17 arguments.
Application20 has NO entry tick. No child or collector execution is assumed. -/
theorem application_evlis_prefix (env : EvaluatorRuntime) (st : AssemblyLisp.EvalState)
    (fuel finish : Nat) (steps cache pending scratch hits : I32) (s : StoreRecord) (m : Memory)
    (caller : Frame) (b : HostBindings) (w : HostWorld) (function arguments environment : Ptr)
    (state : EvaluatorState env st.data.next fuel finish steps cache pending scratch hits s m)
    (instanceEq : caller.inst=env.inst) :
    ∃ actions, BrowserRun b actions
      ⟨s,caller,[const32 (runtimeWord function),const32 (runtimeWord arguments),const32 (runtimeWord environment),.basic (.call 20)],w⟩
      ⟨s,caller,[.local 1 (applicationSavedFrame env.inst function arguments environment st.data.next)
        [.label 1 [] ([const32 (runtimeWord arguments),const32 (runtimeWord environment),.basic (.call 17)]++
          toEList applicationAfterEvlis)]],hitWorld w 4⟩ := by
  let f:=applicationEntryFrame env.inst function arguments environment
  let ready:=applicationSavedFrame env.inst function arguments environment st.data.next
  have call : ReduceTuple
      (s,caller,[const32 (runtimeWord function),const32 (runtimeWord arguments),const32 (runtimeWord environment),.basic (.call 20)])
      (s,caller,[const32 (runtimeWord function),const32 (runtimeWord arguments),const32 (runtimeWord environment),.invoke env.applicationAddress]) :=
    reduce_context (Reduce.call (by rw [instanceEq]; exact env.applicationBinding))
      [const32 (runtimeWord function),const32 (runtimeWord arguments),const32 (runtimeWord environment)] [] rfl
  have invoke : ReduceTuple
      (s,caller,[const32 (runtimeWord function),const32 (runtimeWord arguments),const32 (runtimeWord environment),.invoke env.applicationAddress])
      (s,caller,[.local 1 f [.label 1 [] (toEList EvalCallBody.application)]]) := by
    have native : ReduceTuple
        (s,caller,[const32 (runtimeWord function),const32 (runtimeWord arguments),const32 (runtimeWord environment),.invoke env.applicationAddress])
        (s,caller,[.local 1 {inst:=env.inst,locs:=[.int32 (runtimeWord function),.int32 (runtimeWord arguments),.int32 (runtimeWord environment)]++nZeros [.i32,.i32,.i32]}
          [.label 1 [] (toEList EvalCallBody.application)]]) :=
      Reduce.invokeNative (.funcNative env.inst (.tf [.i32,.i32,.i32] [.i32]) [.i32,.i32,.i32] EvalCallBody.application)
        [.i32,.i32,.i32] [.i32,.i32,.i32] [.int32 (runtimeWord function),.int32 (runtimeWord arguments),.int32 (runtimeWord environment)]
        3 3 (nZeros [.i32,.i32,.i32]) env.inst (by rw [state.funcs]; exact env.applicationClosure)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl
    simpa [f,applicationEntryFrame,nZeros,Int.zero,bitzero,const32] using native
  obtain ⟨entryActions,entryRun,_⟩:=browser_run_of_reduceTrans (.tail (.tail .refl call) invoke) b w
  obtain ⟨hitActions,hit⟩:=browser_hit_call b s f w env.hitAddress 4 env.hitBinding (by rw [state.funcs]; exact env.hitClosure)
  have saved:=application_save_mark env s function arguments environment st.data.next state.countLookup
  have loadArgs : ReduceTuple (s,ready,toEList applicationEvlisCall)
      (s,ready,[const32 (runtimeWord arguments),.basic (.getLocal 2),.basic (.call 17)]) :=
    reduce_append (Reduce.getLocal (by simp [ready,applicationSavedFrame,applicationEntryFrame,setLocalFrame]))
      [.basic (.getLocal 2),.basic (.call 17)]
  have loadEnv : ReduceTuple (s,ready,[const32 (runtimeWord arguments),.basic (.getLocal 2),.basic (.call 17)])
      (s,ready,[const32 (runtimeWord arguments),const32 (runtimeWord environment),.basic (.call 17)]) :=
    reduce_context (Reduce.getLocal (by simp [ready,applicationSavedFrame,applicationEntryFrame,setLocalFrame]))
      [const32 (runtimeWord arguments)] [.basic (.call 17)] rfl
  have fields : ReduceTrans (s,f,toEList (applicationSaveMark++applicationEvlisCall))
      (s,ready,[const32 (runtimeWord arguments),const32 (runtimeWord environment),.basic (.call 17)]) := by
    simpa only [ReduceTrans,ReduceTuple,toEList,List.map_append,List.nil_append] using
      (reduceTrans_append saved (toEList applicationEvlisCall)).tail loadArgs |>.tail loadEnv
  obtain ⟨fieldActions,fieldRun,_⟩:=browser_run_of_reduceTrans fields b (hitWorld w 4)
  have body:=browser_run_trans (browser_run_append hit (toEList (applicationSaveMark++applicationEvlisCall++applicationAfterEvlis)))
    (browser_run_append fieldRun (toEList applicationAfterEvlis))
  have full:=browser_run_trans entryRun (browser_run_native (browser_run_label body 1 []) caller 1)
  refine ⟨entryActions++(hitActions++fieldActions),?_⟩
  simpa only [application_body_split,toEList,List.map_append,List.append_assoc,appendBrowserConfig,
    nativeBrowserConfig,labelBrowserConfig,f,ready] using full

/-- Save the Evlis result and load the ORIGINAL function/environment for Apply19. -/
theorem application_apply_arguments (env : EvaluatorRuntime) (s : StoreRecord)
    (function arguments environment values : Ptr) (mark : Nat) :
    ReduceTrans
      (s,applicationSavedFrame env.inst function arguments environment mark,
        [const32 (runtimeWord values)]++toEList applicationAfterEvlis)
      (s,applicationValuesFrame env.inst function arguments environment mark values,
        [const32 (runtimeWord function),const32 (runtimeWord values),const32 (runtimeWord environment),.basic (.call 19)]++
          toEList ([.setLocal 5]++applicationCollectCall)) := by
  let f:=applicationSavedFrame env.inst function arguments environment mark
  let ready:=applicationValuesFrame env.inst function arguments environment mark values
  let rest:=toEList ([.setLocal 5]++applicationCollectCall)
  have save : ReduceTuple (s,f,[const32 (runtimeWord values),.basic (.setLocal 4)]) (s,ready,[]) :=
    Reduce.setLocal rfl (by simp [f,applicationSavedFrame,applicationEntryFrame,setLocalFrame]) rfl
  have load0 : ReduceTuple (s,ready,toEList applicationApplyCall)
      (s,ready,[const32 (runtimeWord function),.basic (.getLocal 4),.basic (.getLocal 2),.basic (.call 19)]) :=
    reduce_append (Reduce.getLocal (by simp [ready,applicationValuesFrame,applicationSavedFrame,applicationEntryFrame,setLocalFrame]))
      [.basic (.getLocal 4),.basic (.getLocal 2),.basic (.call 19)]
  have load4 : ReduceTuple (s,ready,[const32 (runtimeWord function),.basic (.getLocal 4),.basic (.getLocal 2),.basic (.call 19)])
      (s,ready,[const32 (runtimeWord function),const32 (runtimeWord values),.basic (.getLocal 2),.basic (.call 19)]) :=
    reduce_context (Reduce.getLocal (by simp [ready,applicationValuesFrame,applicationSavedFrame,applicationEntryFrame,setLocalFrame]))
      [const32 (runtimeWord function)] [.basic (.getLocal 2),.basic (.call 19)] rfl
  have load2 : ReduceTuple (s,ready,[const32 (runtimeWord function),const32 (runtimeWord values),.basic (.getLocal 2),.basic (.call 19)])
      (s,ready,[const32 (runtimeWord function),const32 (runtimeWord values),const32 (runtimeWord environment),.basic (.call 19)]) :=
    reduce_context (Reduce.getLocal (by simp [ready,applicationValuesFrame,applicationSavedFrame,applicationEntryFrame,setLocalFrame]))
      [const32 (runtimeWord function),const32 (runtimeWord values)] [.basic (.call 19)] rfl
  have args : ReduceTrans (s,ready,toEList applicationApplyCall)
      (s,ready,[const32 (runtimeWord function),const32 (runtimeWord values),const32 (runtimeWord environment),.basic (.call 19)]) :=
    .tail (.tail (.tail .refl load0) load4) load2
  have saveRest : ReduceTuple (s,f,[const32 (runtimeWord values),.basic (.setLocal 4)]++
      (toEList applicationApplyCall++rest)) (s,ready,toEList applicationApplyCall++rest) := by
    simpa only [ReduceTuple,List.nil_append] using reduce_append save (toEList applicationApplyCall++rest)
  have full:=(FromMathlib.Relation.ReflTransGen.tail .refl saveRest).trans (reduceTrans_append args rest)
  simpa only [ReduceTrans,ReduceTuple,applicationAfterEvlis,toEList,List.map_append,List.map_cons,List.map_nil,
    List.cons_append,List.nil_append,List.append_assoc,rest,f,ready] using full

/-- The collector receives the SAVED pre-Evlis frontier, not the current count. -/
theorem application_collect_arguments (env : EvaluatorRuntime) (s : StoreRecord)
    (function arguments environment values result : Ptr) (mark : Nat) :
    ReduceTrans
      (s,applicationValuesFrame env.inst function arguments environment mark values,
        [const32 (runtimeWord result)]++toEList ([.setLocal 5]++applicationCollectCall))
      (s,setLocalFrame (applicationValuesFrame env.inst function arguments environment mark values) 5
        (.int32 (runtimeWord result)),[const32 (BitVec.ofNat 32 mark),const32 (runtimeWord result),.basic (.call 16)]) := by
  let f:=applicationValuesFrame env.inst function arguments environment mark values
  let ready:=setLocalFrame f 5 (.int32 (runtimeWord result))
  have save : ReduceTuple (s,f,[const32 (runtimeWord result),.basic (.setLocal 5)]) (s,ready,[]) :=
    Reduce.setLocal rfl (by simp [f,applicationValuesFrame,applicationSavedFrame,applicationEntryFrame,setLocalFrame]) rfl
  have load3 : ReduceTuple (s,ready,toEList applicationCollectCall)
      (s,ready,[const32 (BitVec.ofNat 32 mark),.basic (.getLocal 5),.basic (.call 16)]) :=
    reduce_append (Reduce.getLocal (by simp [ready,f,applicationValuesFrame,applicationSavedFrame,applicationEntryFrame,setLocalFrame]))
      [.basic (.getLocal 5),.basic (.call 16)]
  have load5 : ReduceTuple (s,ready,[const32 (BitVec.ofNat 32 mark),.basic (.getLocal 5),.basic (.call 16)])
      (s,ready,[const32 (BitVec.ofNat 32 mark),const32 (runtimeWord result),.basic (.call 16)]) :=
    reduce_context (Reduce.getLocal (by simp [ready,f,applicationValuesFrame,applicationSavedFrame,applicationEntryFrame,setLocalFrame]))
      [const32 (BitVec.ofNat 32 mark)] [.basic (.call 16)] rfl
  have args : ReduceTrans (s,ready,toEList applicationCollectCall)
      (s,ready,[const32 (BitVec.ofNat 32 mark),const32 (runtimeWord result),.basic (.call 16)]) :=
    .tail (.tail .refl load3) load5
  simpa only [ReduceTrans,ReduceTuple,toEList,List.map_append,List.map_cons,List.map_nil,List.cons_append,List.nil_append,f,ready]
    using (FromMathlib.Relation.ReflTransGen.tail .refl (reduce_append save (toEList applicationCollectCall))).trans args

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.application_body_split
#print axioms SectorLisp.WasmBridge.RepairedReader.application_save_mark
#print axioms SectorLisp.WasmBridge.RepairedReader.application_evlis_prefix
#print axioms SectorLisp.WasmBridge.RepairedReader.application_apply_arguments
#print axioms SectorLisp.WasmBridge.RepairedReader.application_collect_arguments
