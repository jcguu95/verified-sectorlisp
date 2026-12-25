import SectorLispWasm.RepairedEvaluatorRuntime
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedEvconRepair
import SectorLispWasm.RepairedEvalSymbolControl

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

def evlisFields : Wasm.Expr := [.getLocal 0,.call 10,.setLocal 2,.getLocal 0,.call 11,.setLocal 3]
def evlisHeadCall : Wasm.Expr := [.getLocal 2,.getLocal 1,.call 22]
def evlisAfterHead : Wasm.Expr := [.setLocal 4,.getLocal 3,.getLocal 1,.call 17,
  .setLocal 5,.getLocal 4,.getLocal 5,.call 12]
def evlisEntryFrame (inst : Instance) (arguments environment : Ptr) : Frame :=
  {inst:=inst,locs:=[.int32 (runtimeWord arguments),.int32 (runtimeWord environment),.int32 0,.int32 0,.int32 0,.int32 0]}
def evlisSavedFrame (inst : Instance) (arguments environment expression savedTail : Ptr) : Frame :=
  {inst:=inst,locs:=[.int32 (runtimeWord arguments),.int32 (runtimeWord environment),
    .int32 (runtimeWord expression),.int32 (runtimeWord savedTail),.int32 0,.int32 0]}

theorem evlis_rest_exact : EvalBody.evlisRest=[.const (.int32 6),.call 3]++
    evlisFields++evlisHeadCall++evlisAfterHead := rfl

/-- The actual car10/cdr11 calls save BOTH expression and original tail before Eval.
No post-Eval fetch or successful recursive execution is assumed. -/
theorem evlis_fields_correct (env : EvaluatorRuntime) (st : AssemblyLisp.EvalState) (fuel finish : Nat)
    (steps cache pending scratch hits : I32) (s : StoreRecord) (m : Memory)
    (arguments environment expression savedTail : Ptr)
    (state : EvaluatorState env st.data.next fuel finish steps cache pending scratch hits s m)
    (memory : EvalMemory st m) (found : AssemblyLisp.fetch st arguments=some (expression,savedTail)) :
    ReduceTrans (s,evlisEntryFrame env.inst arguments environment,toEList evlisFields)
      (s,evlisSavedFrame env.inst arguments environment expression savedTail,[]) := by
  let f:=evlisEntryFrame env.inst arguments environment
  let f2:=setLocalFrame f 2 (.int32 (runtimeWord expression))
  have fields:=memory.fields state.toReadRuntimeState f rfl found
  have car:=binding_field_save s f (runtimeWord arguments) (runtimeWord expression) 0 10 2
    (by simp [f,evlisEntryFrame]) (by simp [f,evlisEntryFrame]) fields.1
  have fields2:=memory.fields state.toReadRuntimeState f2 rfl found
  have cdr:=binding_field_save s f2 (runtimeWord arguments) (runtimeWord savedTail) 0 11 3
    (by simp [f2,f,setLocalFrame,evlisEntryFrame]) (by simp [f2,f,setLocalFrame,evlisEntryFrame]) fields2.2
  have run:=(reduceTrans_append car (toEList [.getLocal 0,.call 11,.setLocal 3])).trans cdr
  simpa only [ReduceTrans,ReduceTuple,evlisFields,toEList,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
    f2,f,setLocalFrame,evlisEntryFrame,evlisSavedFrame,List.set_cons_zero,List.set_cons_succ] using run

/-- Argument loads enter real eval22 in source order. -/
theorem evlis_head_arguments (s : StoreRecord) (inst : Instance)
    (arguments environment expression savedTail : Ptr) :
    ReduceTrans (s,evlisSavedFrame inst arguments environment expression savedTail,toEList evlisHeadCall)
      (s,evlisSavedFrame inst arguments environment expression savedTail,
        [const32 (runtimeWord expression),const32 (runtimeWord environment),.basic (.call 22)]) := by
  let f:=evlisSavedFrame inst arguments environment expression savedTail
  have first : ReduceTuple (s,f,toEList evlisHeadCall)
      (s,f,[const32 (runtimeWord expression),.basic (.getLocal 1),.basic (.call 22)]) :=
    reduce_append (Reduce.getLocal (by simp [f,evlisSavedFrame])) [.basic (.getLocal 1),.basic (.call 22)]
  have second : ReduceTuple (s,f,[const32 (runtimeWord expression),.basic (.getLocal 1),.basic (.call 22)])
      (s,f,[const32 (runtimeWord expression),const32 (runtimeWord environment),.basic (.call 22)]) :=
    reduce_context (Reduce.getLocal (by simp [f,evlisSavedFrame])) [const32 (runtimeWord expression)] [.basic (.call 22)] rfl
  exact .tail (.tail .refl first) second

/-- Complete native17 entry, tick, non-NIL branch, hit6 and BOTH saved fields up to Eval22.
The remaining head/tail/alloc runs belong to the source mutual induction. -/
theorem evlis_head_call_prefix (env : EvaluatorRuntime) (st : AssemblyLisp.EvalState) (fuel finish : Nat)
    (steps cache pending scratch hits : I32) (s : StoreRecord) (m : Memory)
    (caller : Frame) (b : HostBindings) (w : HostWorld)
    (arguments environment expression savedTail : Ptr)
    (state : EvaluatorState env st.data.next fuel finish steps cache pending scratch hits s m)
    (memory : EvalMemory st m) (positive : 0<fuel) (instanceEq : caller.inst=env.inst)
    (different : arguments≠.atom 0) (found : AssemblyLisp.fetch st arguments=some (expression,savedTail)) :
    ∃ actions, BrowserRun b actions
      ⟨s,caller,[const32 (runtimeWord arguments),const32 (runtimeWord environment),.basic (.call 17)],w⟩
      ⟨scanTickStore env.toScanRuntime s fuel steps,caller,
        [.local 1 (evlisSavedFrame env.inst arguments environment expression savedTail)
          [.label 1 [] ([const32 (runtimeWord expression),const32 (runtimeWord environment),.basic (.call 22)]++
            toEList evlisAfterHead)]],hitWorld w 6⟩ := by
  let f:=evlisEntryFrame env.inst arguments environment
  let ready:=evlisSavedFrame env.inst arguments environment expression savedTail
  let s1:=scanTickStore env.toScanRuntime s fuel steps
  have native:=read_native_tick_entry state.toReadRuntimeState positive caller instanceEq 17 env.evlisAddress
    [.i32,.i32] [.i32,.i32,.i32,.i32] [.int32 (runtimeWord arguments),.int32 (runtimeWord environment)]
    (EvalBody.nilCheck 5++EvalBody.evlisRest) env.evlisBinding env.evlisClosure rfl
  have entered : ReduceTrans (s,caller,[const32 (runtimeWord arguments),const32 (runtimeWord environment),.basic (.call 17)])
      (s1,caller,[.local 1 f [.label 1 [] (toEList (EvalBody.nilCheck 5++EvalBody.evlisRest))]]) := by
    simpa [s1,f,vToEList,nZeros,evlisEntryFrame,const32,Int.zero,bitzero] using native
  obtain ⟨entryActions,entryRun,_⟩:=browser_run_of_reduceTrans entered b w
  have state1:=state.afterTick positive
  have encoded:=memory.fetch_encoded found
  have nonzero : runtimeWord arguments≠0 := by
    intro equal
    have zero : runtimeWord (.atom 0)=0 := rfl
    exact different (runtimeWord_injective encoded.1 (by change 0<32768; decide) (equal.trans zero.symm))
  have check:=eval_nonzero_check s1 f (runtimeWord arguments) 5 (by simp [f,evlisEntryFrame]) nonzero
  obtain ⟨checkActions,checkRun,_⟩:=browser_run_of_reduceTrans
    (reduceTrans_append check (toEList EvalBody.evlisRest)) b w
  obtain ⟨hitActions,hit⟩:=browser_hit_call b s1 f w env.hitAddress 6 env.hitBinding
    (by rw [state1.funcs]; exact env.hitClosure)
  have fields:=evlis_fields_correct env st (fuel-1) finish (steps+1) cache pending scratch hits s1 m
    arguments environment expression savedTail state1 memory found
  have args:=evlis_head_arguments s1 env.inst arguments environment expression savedTail
  have fieldArgs : ReduceTrans (s1,f,toEList (evlisFields++evlisHeadCall++evlisAfterHead))
      (s1,ready,[const32 (runtimeWord expression),const32 (runtimeWord environment),.basic (.call 22)]++toEList evlisAfterHead) := by
    simpa only [ReduceTrans,ReduceTuple,toEList,List.map_append,List.nil_append,List.append_assoc,f,ready] using
      (reduceTrans_append fields (toEList (evlisHeadCall++evlisAfterHead))).trans
      (reduceTrans_append args (toEList evlisAfterHead))
  obtain ⟨fieldActions,fieldRun,_⟩:=browser_run_of_reduceTrans fieldArgs b (hitWorld w 6)
  have rest : ∃ actions, BrowserRun b actions ⟨s1,f,toEList EvalBody.evlisRest,w⟩
      ⟨s1,ready,[const32 (runtimeWord expression),const32 (runtimeWord environment),.basic (.call 22)]++
        toEList evlisAfterHead,hitWorld w 6⟩ := by
    refine ⟨hitActions++fieldActions,?_⟩
    simpa only [evlis_rest_exact,toEList,List.map_append,List.map_cons,List.map_nil,List.cons_append,
      List.nil_append,List.append_assoc,appendBrowserConfig,const32] using
      browser_run_trans (browser_run_append hit (toEList (evlisFields++evlisHeadCall++evlisAfterHead))) fieldRun
  obtain ⟨restActions,restRun⟩:=rest
  have body:=browser_run_trans checkRun restRun
  exact ⟨_,browser_run_trans entryRun (browser_run_native (browser_run_label body 1 []) caller 1)⟩

/-- After the head returns, the real recursive call uses local3, the SAVED old tail.
It works in any post-child store; there is no current-heap fetch premise. -/
theorem evlis_saved_tail_arguments (s : StoreRecord) (inst : Instance)
    (arguments environment expression savedTail head : Ptr) :
    ReduceTrans (s,evlisSavedFrame inst arguments environment expression savedTail,
        [const32 (runtimeWord head)]++toEList (evlisAfterHead.take 4))
      (s,setLocalFrame (evlisSavedFrame inst arguments environment expression savedTail) 4 (.int32 (runtimeWord head)),
        [const32 (runtimeWord savedTail),const32 (runtimeWord environment),.basic (.call 17)]) := by
  let f:=evlisSavedFrame inst arguments environment expression savedTail
  let f4:=setLocalFrame f 4 (.int32 (runtimeWord head))
  have save : ReduceTuple (s,f,[const32 (runtimeWord head),.basic (.setLocal 4)]) (s,f4,[]) :=
    Reduce.setLocal rfl (by simp [f,evlisSavedFrame]) rfl
  have tail : ReduceTuple (s,f4,toEList [.getLocal 3,.getLocal 1,.call 17])
      (s,f4,[const32 (runtimeWord savedTail),.basic (.getLocal 1),.basic (.call 17)]) :=
    reduce_append (Reduce.getLocal (by simp [f4,f,setLocalFrame,evlisSavedFrame])) [.basic (.getLocal 1),.basic (.call 17)]
  have environmentLoad : ReduceTuple (s,f4,[const32 (runtimeWord savedTail),.basic (.getLocal 1),.basic (.call 17)])
      (s,f4,[const32 (runtimeWord savedTail),const32 (runtimeWord environment),.basic (.call 17)]) :=
    reduce_context (Reduce.getLocal (by simp [f4,f,setLocalFrame,evlisSavedFrame]))
      [const32 (runtimeWord savedTail)] [.basic (.call 17)] rfl
  have saved : ReduceTuple (s,f,[const32 (runtimeWord head),.basic (.setLocal 4)]++
      toEList [.getLocal 3,.getLocal 1,.call 17])
      (s,f4,toEList [.getLocal 3,.getLocal 1,.call 17]) := by
    simpa only [ReduceTuple,List.nil_append] using
      reduce_append save (toEList [.getLocal 3,.getLocal 1,.call 17])
  have run := FromMathlib.Relation.ReflTransGen.tail
    (FromMathlib.Relation.ReflTransGen.tail
      (FromMathlib.Relation.ReflTransGen.tail .refl saved) tail) environmentLoad
  have code : evlisAfterHead.take 4=[.setLocal 4,.getLocal 3,.getLocal 1,.call 17] := rfl
  rw [code]
  simpa only [ReduceTrans,ReduceTuple,toEList,List.map_cons,List.map_nil,
    List.cons_append,List.nil_append,f,f4] using run

/-- The final allocation receives the saved head and the returned tail, in that order.
No current heap read, allocation result or recursive child execution is a premise. -/
theorem evlis_allocation_arguments (s : StoreRecord) (f : Frame) (head tail : I32)
    (savedHead : f.locs[4]?=some (.int32 head)) (room : 5<f.locs.length) :
    ReduceTrans (s,f,[const32 tail]++toEList (evlisAfterHead.drop 4))
      (s,setLocalFrame f 5 (.int32 tail),[const32 head,const32 tail,.basic (.call 12)]) := by
  let f5:=setLocalFrame f 5 (.int32 tail)
  have save : ReduceTuple (s,f,[const32 tail,.basic (.setLocal 5)]) (s,f5,[]) :=
    Reduce.setLocal rfl room rfl
  have old : f5.locs[4]?=some (.int32 head) := by
    simpa [f5,setLocalFrame] using savedHead
  have new : f5.locs[5]?=some (.int32 tail) := by
    simp [f5,setLocalFrame,room]
  have headLoad : ReduceTuple (s,f5,toEList [.getLocal 4,.getLocal 5,.call 12])
      (s,f5,[const32 head,.basic (.getLocal 5),.basic (.call 12)]) :=
    reduce_append (Reduce.getLocal old) [.basic (.getLocal 5),.basic (.call 12)]
  have tailLoad : ReduceTuple (s,f5,[const32 head,.basic (.getLocal 5),.basic (.call 12)])
      (s,f5,[const32 head,const32 tail,.basic (.call 12)]) :=
    reduce_context (Reduce.getLocal new) [const32 head] [.basic (.call 12)] rfl
  have saved : ReduceTuple (s,f,[const32 tail,.basic (.setLocal 5)]++toEList [.getLocal 4,.getLocal 5,.call 12])
      (s,f5,toEList [.getLocal 4,.getLocal 5,.call 12]) := by
    simpa only [ReduceTuple,List.nil_append] using reduce_append save (toEList [.getLocal 4,.getLocal 5,.call 12])
  have run:=FromMathlib.Relation.ReflTransGen.tail
    (FromMathlib.Relation.ReflTransGen.tail (FromMathlib.Relation.ReflTransGen.tail .refl saved) headLoad) tailLoad
  have code : evlisAfterHead.drop 4=[.setLocal 5,.getLocal 4,.getLocal 5,.call 12] := rfl
  rw [code]
  simpa only [ReduceTrans,ReduceTuple,toEList,List.map_cons,List.map_nil,List.cons_append,List.nil_append,f5] using run

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.evlis_rest_exact
#print axioms SectorLisp.WasmBridge.RepairedReader.evlis_fields_correct
#print axioms SectorLisp.WasmBridge.RepairedReader.evlis_head_arguments
#print axioms SectorLisp.WasmBridge.RepairedReader.evlis_head_call_prefix
#print axioms SectorLisp.WasmBridge.RepairedReader.evlis_saved_tail_arguments

#print axioms SectorLisp.WasmBridge.RepairedReader.evlis_allocation_arguments
