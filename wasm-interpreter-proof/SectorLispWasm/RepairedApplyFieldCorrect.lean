import SectorLispWasm.RepairedEvaluatorRuntime
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedApplyLowControl

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

def applyLowEntryFrame (inst : Instance) (symbol : Nat) (arguments environment : Ptr) : Frame :=
  {inst:=inst,locs:=[.int32 (runtimeWord (.atom symbol)),.int32 (runtimeWord arguments),.int32 (runtimeWord environment)]++
    nZeros [.i32,.i32,.i32,.i32,.i32,.i32,.i32]}
def applyLowFieldsFrame (inst : Instance) (symbol : Nat) (arguments environment first tail : Ptr) : Frame :=
  setLocalFrame (setLocalFrame (applyLowEntryFrame inst symbol arguments environment) 6 (.int32 (runtimeWord first)))
    7 (.int32 (runtimeWord tail))

/-- Full original native19 invocation/tick and low-tag prefix construct both saved
argument fields. This is shared by all source low primitive branches. -/
theorem apply_low_call_prefix (env : EvaluatorRuntime) (semantic : AssemblyLisp.EvalState)
    (fuel finish : Nat) (steps cache pending scratch hits : I32) (s : StoreRecord) (m : Memory)
    (caller : Frame) (symbol : Nat) (arguments environment first tail : Ptr)
    (state : EvaluatorState env semantic.data.next fuel finish steps cache pending scratch hits s m)
    (memory : EvalMemory semantic m) (positive : 0<fuel) (instanceEq : caller.inst=env.inst)
    (low : symbol≤50) (found : AssemblyLisp.fetch semantic arguments=some (first,tail)) :
    ReduceTrans (s,caller,[const32 (runtimeWord (.atom symbol)),const32 (runtimeWord arguments),
      const32 (runtimeWord environment),.basic (.call 19)])
      (scanTickStore env.toScanRuntime s fuel steps,caller,
        [.local 1 (applyLowFieldsFrame env.inst symbol arguments environment first tail)
          [.label 1 [] (toEList (EvalCallBody.apply.drop 15))]]) := by
  let f:=applyLowEntryFrame env.inst symbol arguments environment
  let s1:=scanTickStore env.toScanRuntime s fuel steps
  have native:=read_native_tick_entry state.toReadRuntimeState positive caller instanceEq 19 env.applyAddress
    [.i32,.i32,.i32] [.i32,.i32,.i32,.i32,.i32,.i32,.i32]
    [.int32 (runtimeWord (.atom symbol)),.int32 (runtimeWord arguments),.int32 (runtimeWord environment)]
    (EvalCallBody.apply.drop 1) env.applyBinding env.applyClosure rfl
  have entered : ReduceTrans
      (s,caller,[const32 (runtimeWord (.atom symbol)),const32 (runtimeWord arguments),const32 (runtimeWord environment),.basic (.call 19)])
      (s1,caller,[.local 1 f [.label 1 [] (toEList (EvalCallBody.apply.drop 1))]]) := by
    simpa only [s1,f,applyLowEntryFrame,vToEList,List.map_cons,List.map_nil,List.cons_append,List.nil_append,const32] using native
  have selected:=apply_low_prefix env semantic (fuel-1) finish (steps+1) cache pending scratch hits s1 m f
    symbol arguments first tail (state.afterTick positive) memory rfl
    (by simp [f,applyLowEntryFrame]) (by simp [f,applyLowEntryFrame]) (by simp [f,applyLowEntryFrame,nZeros]) low found
  exact entered.trans (reduceTrans_native_context selected caller 1)

/-- Complete actual native Apply19 CAR, covering EVERY original source CAR
dispatch tag. Entry/tick, prior checks, both argument fields, hit14, full field10
call and both early-return labels are constructed, with exact original result,
unchanged memory/source state, retained evaluator/reader fields and no source I/O. -/
theorem apply_car_correct (env : EvaluatorRuntime) (semantic : AssemblyLisp.EvalState)
    (fuel finish : Nat) (steps cache pending scratch hits : I32) (s : StoreRecord) (m : Memory)
    (caller : Frame) (b : HostBindings) (w : HostWorld) (symbol : Nat)
    (arguments environment first rest head tail : Ptr)
    (state : EvaluatorState env semantic.data.next fuel finish steps cache pending scratch hits s m)
    (memory : EvalMemory semantic m) (positive : 0<fuel) (instanceEq : caller.inst=env.inst)
    (kind : AssemblyLisp.builtinKind symbol=.car)
    (found : AssemblyLisp.fetch semantic arguments=some (first,rest))
    (field : AssemblyLisp.fetch semantic first=some (head,tail)) :
    ∃ actions, BrowserRun b actions
      ⟨s,caller,[const32 (runtimeWord (.atom symbol)),const32 (runtimeWord arguments),
        const32 (runtimeWord environment),.basic (.call 19)],w⟩
      ⟨scanTickStore env.toScanRuntime s fuel steps,caller,[const32 (runtimeWord head)],hitWorld w 14⟩ ∧
      EvaluatorState env semantic.data.next (fuel-1) finish (steps+1) cache pending scratch hits
        (scanTickStore env.toScanRuntime s fuel steps) m ∧ EvaluationEffects w (hitWorld w 14) [] := by
  let s1:=scanTickStore env.toScanRuntime s fuel steps
  let f:=applyLowFieldsFrame env.inst symbol arguments environment first rest
  let after:=toEList (EvalCallBody.apply.drop 31)
  have low:=builtin_low_tag kind (by decide)
  have entered:=apply_low_call_prefix env semantic fuel finish steps cache pending scratch hits s m caller symbol
    arguments environment first rest state memory positive instanceEq low found
  have function : f.locs[0]?=some (.int32 (runtimeWord (.atom symbol))) := by
    simp only [f,applyLowFieldsFrame,setLocalFrame_other _ 7 0 _ (by decide),setLocalFrame_other _ 6 0 _ (by decide)]
    simp [applyLowEntryFrame]
  have selected:=apply_car_select s1 f symbol function kind
  obtain ⟨entryActions,entry,_⟩:=browser_run_of_reduceTrans
    (entered.trans (reduceTrans_native_context selected caller 1)) b w
  have enter : ReduceTuple
      (s1,caller,[.local 1 f [.label 1 [] ([.basic (.block (.result none) EvalCallBody.car)]++after)]])
      (s1,caller,[.local 1 f [.label 1 [] ([.label 0 [] (toEList EvalCallBody.car)]++after)]]) :=
    Reduce.local (reduce_label_context (reduce_append
      (Reduce.block (tn:=[]) (tm:=[]) (vs:=[]) rfl rfl rfl) after) 1)
  obtain ⟨hitActions,hitRun⟩:=browser_hit_call b s1 f w env.hitAddress 14
    env.hitBinding (by rw [(state.afterTick positive).funcs]; exact env.hitClosure)
  have savedFirst : f.locs[6]?=some (.int32 (runtimeWord first)) := by
    simp [f,applyLowFieldsFrame,applyLowEntryFrame,setLocalFrame,nZeros]
  have read : ReduceTuple (s1,f,toEList [.getLocal 6,.call 10,.return_])
      (s1,f,[const32 (runtimeWord first),.basic (.call 10),.basic .return_]) :=
    reduce_append (Reduce.getLocal savedFirst) [.basic (.call 10),.basic .return_]
  have fields:=memory.fields (state.afterTick positive).toReadRuntimeState f rfl field
  obtain ⟨fieldActions,fieldRun,_⟩:=browser_run_of_reduceTrans fields.1 b (hitWorld w 14)
  have body : BrowserRun b (hitActions++[.internal]++fieldActions)
      ⟨s1,f,toEList EvalCallBody.car,w⟩
      ⟨s1,f,[const32 (runtimeWord head),.basic .return_],hitWorld w 14⟩ := by
    have composed:=browser_run_trans
      (BrowserRun.tail (browser_run_append hitRun (toEList [.getLocal 6,.call 10,.return_])) (.internal read))
      (browser_run_append fieldRun [.basic .return_])
    simpa only [EvalCallBody.car,toEList,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
      appendBrowserConfig,const32,hitWorld] using composed
  have wrapped:=browser_run_native (browser_run_label
    (browser_run_append (browser_run_label body 0 []) after) 1 []) caller 1
  exact ⟨_,BrowserRun.tail (browser_run_trans (BrowserRun.tail entry (.internal enter)) wrapped)
    (.internal (copy_atom_return s1 caller f (runtimeWord head) after)),
    state.afterTick positive,EvaluationEffects.hit w 14⟩

/-- These exact full-fetch hypotheses also construct the original source CAR rule. -/
theorem apply_car_source (effects : AssemblyLisp.PrimitiveEffects) {semantic : AssemblyLisp.EvalState}
    {symbol : Nat} {arguments environment first rest head tail : Ptr}
    (kind : AssemblyLisp.builtinKind symbol=.car)
    (found : AssemblyLisp.fetch semantic arguments=some (first,rest))
    (field : AssemblyLisp.fetch semantic first=some (head,tail)) :
    AssemblyLisp.Apply effects semantic (.atom symbol) arguments environment semantic head [] :=
  .car kind found field

/-- Complete actual native Apply19 CDR, covering EVERY original source CDR
dispatch tag. Entry/tick, prior checks, both argument fields, hit15, full field11
call and both early-return labels are constructed, with exact original result,
unchanged memory/source state, retained evaluator/reader fields and no source I/O. -/
theorem apply_cdr_correct (env : EvaluatorRuntime) (semantic : AssemblyLisp.EvalState)
    (fuel finish : Nat) (steps cache pending scratch hits : I32) (s : StoreRecord) (m : Memory)
    (caller : Frame) (b : HostBindings) (w : HostWorld) (symbol : Nat)
    (arguments environment first rest head tail : Ptr)
    (state : EvaluatorState env semantic.data.next fuel finish steps cache pending scratch hits s m)
    (memory : EvalMemory semantic m) (positive : 0<fuel) (instanceEq : caller.inst=env.inst)
    (kind : AssemblyLisp.builtinKind symbol=.cdr)
    (found : AssemblyLisp.fetch semantic arguments=some (first,rest))
    (field : AssemblyLisp.fetch semantic first=some (head,tail)) :
    ∃ actions, BrowserRun b actions
      ⟨s,caller,[const32 (runtimeWord (.atom symbol)),const32 (runtimeWord arguments),
        const32 (runtimeWord environment),.basic (.call 19)],w⟩
      ⟨scanTickStore env.toScanRuntime s fuel steps,caller,[const32 (runtimeWord tail)],hitWorld w 15⟩ ∧
      EvaluatorState env semantic.data.next (fuel-1) finish (steps+1) cache pending scratch hits
        (scanTickStore env.toScanRuntime s fuel steps) m ∧ EvaluationEffects w (hitWorld w 15) [] := by
  let s1:=scanTickStore env.toScanRuntime s fuel steps
  let f:=applyLowFieldsFrame env.inst symbol arguments environment first rest
  let after:=toEList (EvalCallBody.apply.drop 35)
  have low:=builtin_low_tag kind (by decide)
  have entered:=apply_low_call_prefix env semantic fuel finish steps cache pending scratch hits s m caller symbol
    arguments environment first rest state memory positive instanceEq low found
  have function : f.locs[0]?=some (.int32 (runtimeWord (.atom symbol))) := by
    simp only [f,applyLowFieldsFrame,setLocalFrame_other _ 7 0 _ (by decide),setLocalFrame_other _ 6 0 _ (by decide)]
    simp [applyLowEntryFrame]
  have selected:=apply_cdr_select s1 f symbol function kind
  obtain ⟨entryActions,entry,_⟩:=browser_run_of_reduceTrans
    (entered.trans (reduceTrans_native_context selected caller 1)) b w
  have enter : ReduceTuple
      (s1,caller,[.local 1 f [.label 1 [] ([.basic (.block (.result none) EvalCallBody.cdr)]++after)]])
      (s1,caller,[.local 1 f [.label 1 [] ([.label 0 [] (toEList EvalCallBody.cdr)]++after)]]) :=
    Reduce.local (reduce_label_context (reduce_append
      (Reduce.block (tn:=[]) (tm:=[]) (vs:=[]) rfl rfl rfl) after) 1)
  obtain ⟨hitActions,hitRun⟩:=browser_hit_call b s1 f w env.hitAddress 15
    env.hitBinding (by rw [(state.afterTick positive).funcs]; exact env.hitClosure)
  have savedFirst : f.locs[6]?=some (.int32 (runtimeWord first)) := by
    simp [f,applyLowFieldsFrame,applyLowEntryFrame,setLocalFrame,nZeros]
  have read : ReduceTuple (s1,f,toEList [.getLocal 6,.call 11,.return_])
      (s1,f,[const32 (runtimeWord first),.basic (.call 11),.basic .return_]) :=
    reduce_append (Reduce.getLocal savedFirst) [.basic (.call 11),.basic .return_]
  have fields:=memory.fields (state.afterTick positive).toReadRuntimeState f rfl field
  obtain ⟨fieldActions,fieldRun,_⟩:=browser_run_of_reduceTrans fields.2 b (hitWorld w 15)
  have body : BrowserRun b (hitActions++[.internal]++fieldActions)
      ⟨s1,f,toEList EvalCallBody.cdr,w⟩
      ⟨s1,f,[const32 (runtimeWord tail),.basic .return_],hitWorld w 15⟩ := by
    have composed:=browser_run_trans
      (BrowserRun.tail (browser_run_append hitRun (toEList [.getLocal 6,.call 11,.return_])) (.internal read))
      (browser_run_append fieldRun [.basic .return_])
    simpa only [EvalCallBody.cdr,toEList,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
      appendBrowserConfig,const32,hitWorld] using composed
  have wrapped:=browser_run_native (browser_run_label
    (browser_run_append (browser_run_label body 0 []) after) 1 []) caller 1
  exact ⟨_,BrowserRun.tail (browser_run_trans (BrowserRun.tail entry (.internal enter)) wrapped)
    (.internal (copy_atom_return s1 caller f (runtimeWord tail) after)),
    state.afterTick positive,EvaluationEffects.hit w 15⟩

/-- These exact full-fetch hypotheses also construct the original source CDR rule. -/
theorem apply_cdr_source (effects : AssemblyLisp.PrimitiveEffects) {semantic : AssemblyLisp.EvalState}
    {symbol : Nat} {arguments environment first rest head tail : Ptr}
    (kind : AssemblyLisp.builtinKind symbol=.cdr)
    (found : AssemblyLisp.fetch semantic arguments=some (first,rest))
    (field : AssemblyLisp.fetch semantic first=some (head,tail)) :
    AssemblyLisp.Apply effects semantic (.atom symbol) arguments environment semantic tail [] :=
  .cdr kind found field

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.apply_low_call_prefix
#print axioms SectorLisp.WasmBridge.RepairedReader.apply_car_correct
#print axioms SectorLisp.WasmBridge.RepairedReader.apply_car_source
#print axioms SectorLisp.WasmBridge.RepairedReader.apply_cdr_correct
#print axioms SectorLisp.WasmBridge.RepairedReader.apply_cdr_source
