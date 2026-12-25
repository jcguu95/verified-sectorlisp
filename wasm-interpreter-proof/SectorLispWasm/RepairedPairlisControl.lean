import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedPairlisMemory

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

def pairlisGuards : Wasm.Expr := [.getLocal 0,.const (.int32 32768),.relop .i32 (.i (.ge .u)),
  .const (.int32 13),.const (.int32 0),.call 5,
  .getLocal 1,.const (.int32 32768),.relop .i32 (.i (.ge .u)),.const (.int32 14),.const (.int32 0),.call 5]
def pairlisFields : Wasm.Expr := [.getLocal 0,.call 10,.setLocal 3,.getLocal 0,.call 11,.setLocal 4,
  .getLocal 1,.call 10,.setLocal 5,.getLocal 1,.call 11,.setLocal 6]
def pairlisAllocFirst : Wasm.Expr := [.getLocal 3,.getLocal 5,.call 12]
def pairlisAllocRest : Wasm.Expr := [.setLocal 7,.getLocal 4,.getLocal 6,.getLocal 7,.getLocal 2,.call 12,.call 14]
def pairlisEntryFrame (inst : Instance) (parameters arguments environment : Ptr) : Frame :=
  {inst:=inst,locs:=[.int32 (runtimeWord parameters),.int32 (runtimeWord arguments),.int32 (runtimeWord environment),
    .int32 0,.int32 0,.int32 0,.int32 0,.int32 0]}
def pairlisFieldsFrame (inst : Instance) (parameters arguments environment p ps q qs : Ptr) : Frame :=
  {inst:=inst,locs:=[.int32 (runtimeWord parameters),.int32 (runtimeWord arguments),.int32 (runtimeWord environment),
    .int32 (runtimeWord p),.int32 (runtimeWord ps),.int32 (runtimeWord q),.int32 (runtimeWord qs),.int32 0]}

theorem pairlis_rest_exact : BindingBody.pairlisRest=[.const (.int32 21),.call 3]++
    pairlisGuards++pairlisFields++pairlisAllocFirst++pairlisAllocRest := rfl

/-- The actual NIL test executes its empty branch on an encoded parameter cell. -/
theorem pairlis_nonempty_check (s : StoreRecord) (f : Frame) (index : Nat)
    (saved : f.locs[0]?=some (.int32 (runtimeWord (.cell index)))) (encoded : Encodable (.cell index)) :
    ReduceTrans (s,f,toEList BindingBody.pairlisCheck) (s,f,[]) := by
  let p:=runtimeWord (.cell index)
  let branch : AdministrativeInstruction:=.basic (.if_ (.result none) BindingBody.pairlisNil [])
  have read : ReduceTuple (s,f,toEList BindingBody.pairlisCheck)
      (s,f,[const32 p,.basic (.testop .i32 .eqz),branch]) :=
    reduce_append (Reduce.getLocal saved) [.basic (.testop .i32 .eqz),branch]
  have zero : wasmBool (Int.ieqz p)=0 := by
    have nonzero : p≠0 :=assoc_cell_nonzero index encoded
    have different : (0:I32)≠p :=Ne.symm nonzero
    simp [Int.ieqz,Int.ieq,Int.zero,wasmBool]; exact different
  have test : ReduceTuple (s,f,[const32 p,.basic (.testop .i32 .eqz),branch]) (s,f,[const32 0,branch]) := by
    simpa only [ReduceTuple,const32,zero,List.cons_append,List.nil_append] using
      reduce_append (Reduce.simple (ReduceSimple.testopI32 (c:=p))) [branch]
  have select : ReduceTuple (s,f,[const32 0,branch]) (s,f,[.basic (.block (.result none) [])]) := .simple (.ifFalse rfl)
  have check : ReduceTrans (s,f,toEList BindingBody.pairlisCheck) (s,f,[.basic (.block (.result none) [])]) :=
    .tail (.tail (.tail .refl read) test) select
  exact check.trans (void_block_execution (.refl : ReduceTrans (s,f,toEList []) (s,f,[])))

/-- Source parameter and argument fetches construct both guards and all four native field calls. -/
theorem pairlis_fields_correct (env : AssocRuntime) (st : Lisp.State) (fuel finish : Nat)
    (steps cache pending scratch : I32) (s : StoreRecord) (m : Memory)
    (parameters arguments environment p ps q qs : Ptr)
    (state : ReadRuntimeState env.toReadRuntime st.next fuel finish steps cache pending scratch s m)
    (memory : AssocMemory st.heap st.next m)
    (hp : Lisp.fetch st.heap parameters=some (p,ps)) (hq : Lisp.fetch st.heap arguments=some (q,qs)) :
    ReduceTrans (s,pairlisEntryFrame env.inst parameters arguments environment,toEList (pairlisGuards++pairlisFields))
      (s,pairlisFieldsFrame env.inst parameters arguments environment p ps q qs,[]) := by
  obtain ⟨pi,pe,pfound,proom,pEncoded,ep,eps⟩:=memory.fetch_cell hp
  obtain ⟨qi,qe,qfound,qroom,qEncoded,eq,eqs⟩:=memory.fetch_cell hq
  let f:=pairlisEntryFrame env.inst parameters arguments environment
  let f3:=setLocalFrame f 3 (.int32 (runtimeWord p))
  let f4:=setLocalFrame f3 4 (.int32 (runtimeWord ps))
  let f5:=setLocalFrame f4 5 (.int32 (runtimeWord q))
  let f6:=setLocalFrame f5 6 (.int32 (runtimeWord qs))
  have saved0 : f.locs[0]?=some (.int32 (runtimeWord parameters)) := by simp [f,pairlisEntryFrame]
  have saved1 : f.locs[1]?=some (.int32 (runtimeWord arguments)) := by simp [f,pairlisEntryFrame]
  have requireClosure : s.funcs[env.requireAddress]?=some (.funcNative f.inst (.tf [.i32,.i32,.i32] []) [] GuardBody.requireBody) := by
    rw [state.funcs]; exact env.requireClosure
  have guard0:=binding_cell_guard s f pi 0 env.requireAddress 13 (by simpa only [pe] using saved0)
    (by simpa only [pe] using pEncoded) env.requireBinding requireClosure
  have guard1:=binding_cell_guard s f qi 1 env.requireAddress 14 (by simpa only [qe] using saved1)
    (by simpa only [qe] using qEncoded) env.requireBinding requireClosure
  have guards : ReduceTrans (s,f,toEList pairlisGuards) (s,f,[]) := by
    simpa only [ReduceTrans,ReduceTuple,pairlisGuards,toEList,List.map_append,List.map_cons,List.map_nil,
      List.cons_append,List.nil_append,List.append_assoc] using
      (reduceTrans_append guard0 (toEList [.getLocal 1,.const (.int32 32768),.relop .i32 (.i (.ge .u)),
        .const (.int32 14),.const (.int32 0),.call 5])).trans guard1
  have saved2 : f.locs[0]?=some (.int32 (runtimeWord parameters)) := by
    simp [f,pairlisEntryFrame]
  have field0:=memory.fields state f rfl hp
  have step0:=binding_field_save s f (runtimeWord parameters) (runtimeWord p) 0 10 3 saved2
    (by simp [f,pairlisEntryFrame]) field0.1
  have saved3 : f3.locs[0]?=some (.int32 (runtimeWord parameters)) := by
    simp [f3,f,setLocalFrame,pairlisEntryFrame]
  have field1:=memory.fields state f3 rfl hp
  have step1:=binding_field_save s f3 (runtimeWord parameters) (runtimeWord ps) 0 11 4 saved3
    (by simp [f3,f,setLocalFrame,pairlisEntryFrame]) field1.2
  have saved4 : f4.locs[1]?=some (.int32 (runtimeWord arguments)) := by
    simp [f4,f3,f,setLocalFrame,pairlisEntryFrame]
  have field2:=memory.fields state f4 rfl hq
  have step2:=binding_field_save s f4 (runtimeWord arguments) (runtimeWord q) 1 10 5 saved4
    (by simp [f4,f3,f,setLocalFrame,pairlisEntryFrame]) field2.1
  have saved5 : f5.locs[1]?=some (.int32 (runtimeWord arguments)) := by
    simp [f5,f4,f3,f,setLocalFrame,pairlisEntryFrame]
  have field3:=memory.fields state f5 rfl hq
  have step3:=binding_field_save s f5 (runtimeWord arguments) (runtimeWord qs) 1 11 6 saved5
    (by simp [f5,f4,f3,f,setLocalFrame,pairlisEntryFrame]) field3.2
  have fields:=((reduceTrans_append step0 (toEList [.getLocal 0,.call 11,.setLocal 4,.getLocal 1,.call 10,.setLocal 5,
    .getLocal 1,.call 11,.setLocal 6])).trans
    (reduceTrans_append step1 (toEList [.getLocal 1,.call 10,.setLocal 5,.getLocal 1,.call 11,.setLocal 6]))).trans
    ((reduceTrans_append step2 (toEList [.getLocal 1,.call 11,.setLocal 6])).trans step3)
  have all:=(reduceTrans_append guards (toEList pairlisFields)).trans fields
  simpa only [ReduceTrans,ReduceTuple,pairlisFields,toEList,List.map_append,List.map_cons,List.map_nil,List.cons_append,
    List.nil_append,List.append_assoc,f,f3,f4,f5,f6,setLocalFrame,pairlisEntryFrame,pairlisFieldsFrame,
    List.set_cons_zero,List.set_cons_succ] using all

/-- Native call14/tick/check/hit21 and source-derived guards/fields reach the exact allocation suffix. -/
theorem pairlis_binding_entry (env : AssocRuntime) (b : HostBindings) (st : Lisp.State) (fuel finish : Nat)
    (steps cache pending scratch : I32) (s : StoreRecord) (m : Memory) (caller : Frame) (w : HostWorld)
    (parameters arguments environment p ps q qs : Ptr)
    (state : ReadRuntimeState env.toReadRuntime st.next fuel finish steps cache pending scratch s m)
    (memory : AssocMemory st.heap st.next m) (positive : 0<fuel) (instanceEq : caller.inst=env.inst)
    (hp : Lisp.fetch st.heap parameters=some (p,ps)) (hq : Lisp.fetch st.heap arguments=some (q,qs)) :
    ∃ actions, BrowserRun b actions
      ⟨s,caller,[const32 (runtimeWord parameters),const32 (runtimeWord arguments),const32 (runtimeWord environment),.basic (.call 14)],w⟩
      ⟨scanTickStore env.toScanRuntime s fuel steps,caller,
        [.local 1 (pairlisFieldsFrame env.inst parameters arguments environment p ps q qs)
          [.label 1 [] (toEList (pairlisAllocFirst++pairlisAllocRest))]],hitWorld w 21⟩ := by
  let f:=pairlisEntryFrame env.inst parameters arguments environment
  let s1:=scanTickStore env.toScanRuntime s fuel steps
  have state1:=state.afterTick positive
  have native:=read_native_tick_entry state positive caller instanceEq 14 env.pairlisAddress [.i32,.i32,.i32]
    [.i32,.i32,.i32,.i32,.i32] [.int32 (runtimeWord parameters),.int32 (runtimeWord arguments),.int32 (runtimeWord environment)]
    (BindingBody.pairlisCheck++BindingBody.pairlisRest) env.pairlisBinding env.pairlisClosure rfl
  have entered : ReduceTrans
      (s,caller,[const32 (runtimeWord parameters),const32 (runtimeWord arguments),const32 (runtimeWord environment),.basic (.call 14)])
      (s1,caller,[.local 1 f [.label 1 [] (toEList (BindingBody.pairlisCheck++BindingBody.pairlisRest))]]) := by
    simpa [s1,f,vToEList,nZeros,pairlisEntryFrame,const32,Int.zero,bitzero] using native
  obtain ⟨entryActions,entryRun,_⟩:=browser_run_of_reduceTrans entered b w
  obtain ⟨index,equal,_,_,encoded,_,_⟩:=memory.fetch_cell hp
  have check:=pairlis_nonempty_check s1 f index (by simp [f,pairlisEntryFrame,equal]) (by simpa only [equal] using encoded)
  obtain ⟨checkActions,checkRun,_⟩:=browser_run_of_reduceTrans
    (reduceTrans_append check (toEList BindingBody.pairlisRest)) b w
  obtain ⟨hitActions,hit⟩:=browser_hit_call b s1 f w env.hitAddress 21 env.hitBinding (by rw [state1.funcs]; exact env.hitClosure)
  have fields:=pairlis_fields_correct env st (fuel-1) finish (steps+1) cache pending scratch s1 m
    parameters arguments environment p ps q qs state1 memory hp hq
  obtain ⟨fieldActions,fieldRun,_⟩:=browser_run_of_reduceTrans
    (reduceTrans_append fields (toEList (pairlisAllocFirst++pairlisAllocRest))) b (hitWorld w 21)
  have afterCheck : BrowserRun b checkActions ⟨s1,f,toEList (BindingBody.pairlisCheck++BindingBody.pairlisRest),w⟩
      ⟨s1,f,toEList BindingBody.pairlisRest,w⟩ := by simpa only [toEList,List.map_append,List.nil_append] using checkRun
  have hitSuffix:=browser_run_append hit (toEList (pairlisGuards++pairlisFields++pairlisAllocFirst++pairlisAllocRest))
  have afterHit : BrowserRun b (hitActions++fieldActions) ⟨s1,f,toEList BindingBody.pairlisRest,w⟩
      ⟨s1,pairlisFieldsFrame env.inst parameters arguments environment p ps q qs,toEList (pairlisAllocFirst++pairlisAllocRest),hitWorld w 21⟩ := by
    simpa only [pairlis_rest_exact,toEList,List.map_append,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
      List.append_assoc,appendBrowserConfig,const32,hitWorld,f] using browser_run_trans hitSuffix fieldRun
  have wrapped:=browser_run_native (browser_run_label (browser_run_trans afterCheck afterHit) 1 []) caller 1
  exact ⟨_,browser_run_trans entryRun wrapped⟩

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.pairlis_rest_exact
#print axioms SectorLisp.WasmBridge.RepairedReader.pairlis_nonempty_check
#print axioms SectorLisp.WasmBridge.RepairedReader.pairlis_fields_correct
#print axioms SectorLisp.WasmBridge.RepairedReader.pairlis_binding_entry
