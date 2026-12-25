import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedBindingControl

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- The native comparison tests represented pointer identity, with first-match precedence. -/
theorem assoc_selection (s : StoreRecord) (f : Frame) (key other : Ptr)
    (keyEncoded : Encodable key) (otherEncoded : Encodable other)
    (savedKey : f.locs[0]?=some (.int32 (runtimeWord key)))
    (savedOther : f.locs[4]?=some (.int32 (runtimeWord other))) :
    ReduceTrans (s,f,toEList assocSelection)
      (s,f,[.basic (.block (.result none) (if other=key then BindingBody.assocHit else []))]) := by
  let branch : AdministrativeInstruction:=.basic (.if_ (.result none) BindingBody.assocHit [])
  have readOther : ReduceTuple (s,f,toEList assocSelection)
      (s,f,[const32 (runtimeWord other),.basic (.getLocal 0),.basic (.relop .i32 (.i .eq)),branch]) :=
    reduce_append (Reduce.getLocal savedOther) [.basic (.getLocal 0),.basic (.relop .i32 (.i .eq)),branch]
  have readKey : ReduceTuple
      (s,f,[const32 (runtimeWord other),.basic (.getLocal 0),.basic (.relop .i32 (.i .eq)),branch])
      (s,f,[const32 (runtimeWord other),const32 (runtimeWord key),.basic (.relop .i32 (.i .eq)),branch]) :=
    reduce_context (Reduce.getLocal savedKey) [const32 (runtimeWord other)] [.basic (.relop .i32 (.i .eq)),branch] rfl
  have compare : ReduceTuple
      (s,f,[const32 (runtimeWord other),const32 (runtimeWord key),.basic (.relop .i32 (.i .eq)),branch])
      (s,f,[const32 (wasmBool (decide (other=key))),branch]) := by
    simpa only [ReduceTuple,List.cons_append,List.nil_append] using
      reduce_append (eq_machine_step otherEncoded keyEncoded s f) [branch]
  have prepared:=FromMathlib.Relation.ReflTransGen.tail
    (FromMathlib.Relation.ReflTransGen.tail (FromMathlib.Relation.ReflTransGen.tail .refl readOther) readKey) compare
  by_cases equal : other=key
  · have select : ReduceTuple (s,f,[const32 1,branch])
        (s,f,[.basic (.block (.result none) BindingBody.assocHit)]) := .simple (.ifTrue (by decide))
    have ready : ReduceTrans (s,f,toEList assocSelection) (s,f,[const32 1,branch]) := by
      simpa [ReduceTrans,ReduceTuple,equal,wasmBool,Int.one,Int.zero] using prepared
    simpa [ReduceTrans,ReduceTuple,equal,wasmBool,Int.one,Int.zero] using ready.tail select
  · have select : ReduceTuple (s,f,[const32 0,branch])
        (s,f,[.basic (.block (.result none) [])]) := .simple (.ifFalse rfl)
    have ready : ReduceTrans (s,f,toEList assocSelection) (s,f,[const32 0,branch]) := by
      simpa [ReduceTrans,ReduceTuple,equal,wasmBool,Int.one,Int.zero] using prepared
    simpa [ReduceTrans,ReduceTuple,equal,wasmBool,Int.one,Int.zero] using ready.tail select

/-- First-match hit18, value load and original early native return. -/
theorem assoc_hit_suffix (env : AssocRuntime) (b : HostBindings) (s : StoreRecord) (caller : Frame)
    (w : HostWorld) (key environment binding tail value : Ptr)
    (keyEncoded : Encodable key) (funcs : s.funcs=env.funcs) :
    ∃ actions, BrowserRun b actions
      ⟨s,caller,[.local 1 (assocFieldsFrame env.inst key environment binding tail key value)
        [.label 1 [] (toEList (assocSelection++assocMiss))]],w⟩
      ⟨s,caller,[const32 (runtimeWord value)],hitWorld w 18⟩ := by
  let f:=assocFieldsFrame env.inst key environment binding tail key value
  have select:=assoc_selection s f key key keyEncoded keyEncoded (by simp [f,assocFieldsFrame]) (by simp [f,assocFieldsFrame])
  have selected : ReduceTrans (s,caller,[.local 1 f [.label 1 [] (toEList (assocSelection++assocMiss))]])
      (s,caller,[.local 1 f [.label 1 [] ([.basic (.block (.result none) BindingBody.assocHit)]++toEList assocMiss)]]) := by
    simpa only [ReduceTrans,ReduceTuple,toEList,List.map_append,ite_true] using
      reduceTrans_native_context (reduceTrans_append select (toEList assocMiss)) caller 1
  obtain ⟨preActions,pre,_⟩:=browser_run_of_reduceTrans selected b w
  have enter : ReduceTuple
      (s,caller,[.local 1 f [.label 1 [] ([.basic (.block (.result none) BindingBody.assocHit)]++toEList assocMiss)]])
      (s,caller,[.local 1 f [.label 1 [] ([.label 0 [] (toEList BindingBody.assocHit)]++toEList assocMiss)]]) :=
    Reduce.local (reduce_label_context (reduce_append
      (Reduce.block (tn:=[]) (tm:=[]) (vs:=[]) rfl rfl rfl) (toEList assocMiss)) 1)
  obtain ⟨hitActions,hit⟩:=browser_hit_call b s f w env.hitAddress 18 env.hitBinding (by rw [funcs]; exact env.hitClosure)
  have load : ReduceTuple (s,f,[.basic (.getLocal 5),.basic .return_])
      (s,f,[const32 (runtimeWord value),.basic .return_]) :=
    reduce_append (Reduce.getLocal (by simp [f,assocFieldsFrame])) [.basic .return_]
  have body : BrowserRun b (hitActions++[.internal]) ⟨s,f,toEList BindingBody.assocHit,w⟩
      ⟨s,f,[const32 (runtimeWord value),.basic .return_],hitWorld w 18⟩ := by
    simpa only [hitWorld,BindingBody.assocHit,toEList,List.map_cons,List.map_nil,List.cons_append,
      List.nil_append,appendBrowserConfig,const32] using
      BrowserRun.tail (browser_run_append hit [.basic (.getLocal 5),.basic .return_]) (.internal load)
  have wrapped:=browser_run_native (browser_run_label
    (browser_run_append (browser_run_label body 0 []) (toEList assocMiss)) 1 []) caller 1
  exact ⟨_,BrowserRun.tail (browser_run_trans (BrowserRun.tail pre (.internal enter)) wrapped)
    (.internal (copy_atom_return s caller f (runtimeWord value) (toEList assocMiss)))⟩

/-- A miss executes the empty branch, hit19 and both original recursive arguments.
It reaches the actual native child invocation without assuming its execution. -/
theorem assoc_miss_prefix (env : AssocRuntime) (b : HostBindings) (s : StoreRecord) (w : HostWorld)
    (key environment binding tail other value : Ptr) (keyEncoded : Encodable key)
    (otherEncoded : Encodable other) (different : key≠other) (funcs : s.funcs=env.funcs) :
    ∃ actions, BrowserRun b actions
      ⟨s,assocFieldsFrame env.inst key environment binding tail other value,toEList (assocSelection++assocMiss),w⟩
      ⟨s,assocFieldsFrame env.inst key environment binding tail other value,
        [const32 (runtimeWord key),const32 (runtimeWord tail),.basic (.call 13)],hitWorld w 19⟩ := by
  let f:=assocFieldsFrame env.inst key environment binding tail other value
  have select:=assoc_selection s f key other keyEncoded otherEncoded
    (by simp [f,assocFieldsFrame]) (by simp [f,assocFieldsFrame])
  have check : ReduceTrans (s,f,toEList assocSelection) (s,f,[]) := by
    have selected : ReduceTrans (s,f,toEList assocSelection) (s,f,[.basic (.block (.result none) [])]) := by
      simpa only [show other≠key from Ne.symm different,ite_false] using select
    exact selected.trans (void_block_execution (.refl : ReduceTrans (s,f,toEList []) (s,f,[])))
  obtain ⟨checkActions,checked,_⟩:=browser_run_of_reduceTrans (reduceTrans_append check (toEList assocMiss)) b w
  obtain ⟨hitActions,hit⟩:=browser_hit_call b s f w env.hitAddress 19 env.hitBinding (by rw [funcs]; exact env.hitClosure)
  have readKey : ReduceTuple (s,f,toEList [.getLocal 0,.getLocal 3,.call 13])
      (s,f,[const32 (runtimeWord key),.basic (.getLocal 3),.basic (.call 13)]) :=
    reduce_append (Reduce.getLocal (by simp [f,assocFieldsFrame])) [.basic (.getLocal 3),.basic (.call 13)]
  have readTail : ReduceTuple (s,f,[const32 (runtimeWord key),.basic (.getLocal 3),.basic (.call 13)])
      (s,f,[const32 (runtimeWord key),const32 (runtimeWord tail),.basic (.call 13)]) :=
    reduce_context (Reduce.getLocal (by simp [f,assocFieldsFrame])) [const32 (runtimeWord key)] [.basic (.call 13)] rfl
  have body:=BrowserRun.tail (BrowserRun.tail
    (browser_run_append hit (toEList [.getLocal 0,.getLocal 3,.call 13])) (.internal readKey)) (.internal readTail)
  have checked' : BrowserRun b checkActions ⟨s,f,toEList (assocSelection++assocMiss),w⟩
      ⟨s,f,toEList assocMiss,w⟩ := by
    simpa only [toEList,List.map_append,List.nil_append] using checked
  have body' : BrowserRun b (hitActions++[.internal]++[.internal]) ⟨s,f,toEList assocMiss,w⟩
      ⟨s,f,[const32 (runtimeWord key),const32 (runtimeWord tail),.basic (.call 13)],hitWorld w 19⟩ := by
    simpa only [assocMiss,toEList,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
      appendBrowserConfig,const32,hitWorld] using body
  exact ⟨_,browser_run_trans checked' body'⟩

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.assoc_selection
#print axioms SectorLisp.WasmBridge.RepairedReader.assoc_hit_suffix
#print axioms SectorLisp.WasmBridge.RepairedReader.assoc_miss_prefix
