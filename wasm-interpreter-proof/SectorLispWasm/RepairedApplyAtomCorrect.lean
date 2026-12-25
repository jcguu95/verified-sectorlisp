import SectorLispWasm.RepairedEvaluatorRuntime
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedApplyFieldCorrect

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- Source ATOM dispatch uniquely determines tag50. -/
theorem builtin_atom_tag {symbol : Nat} (source : AssemblyLisp.builtinKind symbol=.atom) : symbol=50 := by
  have low:=builtin_low_tag source (by decide)
  by_cases atom : symbol=50
  · exact atom
  by_cases print : symbol=28
  · simp [AssemblyLisp.builtinKind,print] at source
  by_cases read : symbol=23
  · simp [AssemblyLisp.builtinKind,read] at source
  by_cases car : symbol=34
  · simp [AssemblyLisp.builtinKind,car] at source
  by_cases cdr : symbol<42
  · simp [AssemblyLisp.builtinKind,show ¬50<symbol from by omega,atom,print,read,car,cdr] at source
  by_cases cons : symbol=42 <;>
    simp [AssemblyLisp.builtinKind,show ¬50<symbol from by omega,atom,print,read,car,cdr,cons] at source

/-- Execute the original ATOM50 comparison and select its exact void branch. -/
theorem apply_atom_select (s : StoreRecord) (f : Frame) (symbol : Nat)
    (function : f.locs[0]?=some (.int32 (runtimeWord (.atom symbol))))
    (source : AssemblyLisp.builtinKind symbol=.atom) :
    ReduceTrans (s,f,toEList (EvalCallBody.apply.drop 15))
      (s,f,[.basic (.block (.result none) EvalCallBody.atom)]++toEList (EvalCallBody.apply.drop 19)) := by
  have tag:=builtin_atom_tag source
  have condition : appRelop (.i .eq) (.int32 (runtimeWord (.atom symbol))) (.int32 50)=true := by
    simpa [BitVec.ofNat_eq_ofNat,tag] using apply_low_tag_eq symbol 50 (builtin_low_tag source (by decide)) (by decide)
  have select:=local_relation_true s f 0 (runtimeWord (.atom symbol)) 50 .eq EvalCallBody.atom function condition
  have code : EvalCallBody.apply.drop 15=localRelationCheck 0 50 .eq EvalCallBody.atom++EvalCallBody.apply.drop 19 := rfl
  rw [code]
  simpa only [ReduceTrans,ReduceTuple,toEList,List.map_append] using
    reduceTrans_append select (toEList (EvalCallBody.apply.drop 19))

def applyAtomValue : Wasm.Expr := [.getLocal 6,.const (.int32 32768),.relop .i32 (.i (.lt .u)),
  .if_ (.result (some .i32)) [.const (.int32 4)] [.const (.int32 0)]]

/-- Real unsigned tag test and typed if/block produce the original truth/NIL value. -/
theorem apply_atom_value (s : StoreRecord) (f : Frame) (first : Ptr)
    (saved : f.locs[6]?=some (.int32 (runtimeWord first))) (encoded : Encodable first) :
    ReduceTrans (s,f,toEList applyAtomValue) (s,f,[const32 (runtimeWord (AssemblyLisp.atomResult first))]) := by
  let branch : AdministrativeInstruction:=.basic (.if_ (.result (some .i32)) [.const (.int32 4)] [.const (.int32 0)])
  have read : ReduceTuple (s,f,toEList applyAtomValue)
      (s,f,[const32 (runtimeWord first),const32 32768,.basic (.relop .i32 (.i (.lt .u))),branch]) :=
    reduce_append (Reduce.getLocal saved) [const32 32768,.basic (.relop .i32 (.i (.lt .u))),branch]
  have compare : ReduceTuple (s,f,[const32 (runtimeWord first),const32 32768,.basic (.relop .i32 (.i (.lt .u))),branch])
      (s,f,[const32 (wasmBool (atomBool first)),branch]) := reduce_append (atom_machine_step encoded s f) [branch]
  have tested : ReduceTrans (s,f,toEList applyAtomValue) (s,f,[const32 (wasmBool (atomBool first)),branch]) :=
    .tail (.tail .refl read) compare
  cases first with
  | atom symbol =>
    have select : ReduceTuple (s,f,[const32 (wasmBool (atomBool (.atom symbol))),branch])
        (s,f,[.basic (.block (.result (some .i32)) [.const (.int32 4)])]) := by
      simpa [atomBool,wasmBool,branch,Int.one,Int.zero,ReduceTuple,const32] using
        (Reduce.simple (.ifTrue (n:=(1:I32)) (tf:=.result (some .i32))
          (e1s:=[.const (.int32 4)]) (e2s:=[.const (.int32 0)]) (by decide)))
    have block : ReduceTrans (s,f,[.basic (.block (.result (some .i32)) [.const (.int32 4)])])
        (s,f,[const32 4]) := value_block_execution .refl
    simpa only [ReduceTrans,ReduceTuple,AssemblyLisp.atomResult,AssemblyLisp.truth,runtimeWord,SlispCompiler.pointerWord,
      BitVec.ofNat_eq_ofNat] using (tested.tail select).trans block
  | cell index =>
    have select : ReduceTuple (s,f,[const32 (wasmBool (atomBool (.cell index))),branch])
        (s,f,[.basic (.block (.result (some .i32)) [.const (.int32 0)])]) := by
      simpa [atomBool,wasmBool,branch,Int.one,Int.zero,ReduceTuple,const32] using
        (Reduce.simple (.ifFalse (n:=(0:I32)) (tf:=.result (some .i32))
          (e1s:=[.const (.int32 4)]) (e2s:=[.const (.int32 0)]) rfl))
    have block : ReduceTrans (s,f,[.basic (.block (.result (some .i32)) [.const (.int32 0)])])
        (s,f,[const32 0]) := value_block_execution .refl
    simpa only [ReduceTrans,ReduceTuple,AssemblyLisp.atomResult,runtimeWord,SlispCompiler.pointerWord,BitVec.ofNat_eq_ofNat] using
      (tested.tail select).trans block

/-- Complete actual Apply19 ATOM, including native entry/tick, both argument field
calls, hit13, real tag test/typed result block and both caller return labels.
The exact original result, full evaluator state and no source I/O are retained. -/
theorem apply_atom_correct (env : EvaluatorRuntime) (semantic : AssemblyLisp.EvalState)
    (fuel finish : Nat) (steps cache pending scratch hits : I32) (s : StoreRecord) (m : Memory)
    (caller : Frame) (b : HostBindings) (w : HostWorld) (symbol : Nat)
    (arguments environment first rest : Ptr)
    (state : EvaluatorState env semantic.data.next fuel finish steps cache pending scratch hits s m)
    (memory : EvalMemory semantic m) (positive : 0<fuel) (instanceEq : caller.inst=env.inst)
    (kind : AssemblyLisp.builtinKind symbol=.atom)
    (found : AssemblyLisp.fetch semantic arguments=some (first,rest)) :
    ∃ actions, BrowserRun b actions
      ⟨s,caller,[const32 (runtimeWord (.atom symbol)),const32 (runtimeWord arguments),
        const32 (runtimeWord environment),.basic (.call 19)],w⟩
      ⟨scanTickStore env.toScanRuntime s fuel steps,caller,
        [const32 (runtimeWord (AssemblyLisp.atomResult first))],hitWorld w 13⟩ ∧
      EvaluatorState env semantic.data.next (fuel-1) finish (steps+1) cache pending scratch hits
        (scanTickStore env.toScanRuntime s fuel steps) m ∧ EvaluationEffects w (hitWorld w 13) [] := by
  let s1:=scanTickStore env.toScanRuntime s fuel steps
  let f:=applyLowFieldsFrame env.inst symbol arguments environment first rest
  let after:=toEList (EvalCallBody.apply.drop 19)
  have entered:=apply_low_call_prefix env semantic fuel finish steps cache pending scratch hits s m caller symbol
    arguments environment first rest state memory positive instanceEq (builtin_low_tag kind (by decide)) found
  have function : f.locs[0]?=some (.int32 (runtimeWord (.atom symbol))) := by
    simp only [f,applyLowFieldsFrame,setLocalFrame_other _ 7 0 _ (by decide),setLocalFrame_other _ 6 0 _ (by decide)]
    simp [applyLowEntryFrame]
  have selected:=apply_atom_select s1 f symbol function kind
  obtain ⟨entryActions,entry,_⟩:=browser_run_of_reduceTrans
    (entered.trans (reduceTrans_native_context selected caller 1)) b w
  have enter : ReduceTuple
      (s1,caller,[.local 1 f [.label 1 [] ([.basic (.block (.result none) EvalCallBody.atom)]++after)]])
      (s1,caller,[.local 1 f [.label 1 [] ([.label 0 [] (toEList EvalCallBody.atom)]++after)]]) :=
    Reduce.local (reduce_label_context (reduce_append
      (Reduce.block (tn:=[]) (tm:=[]) (vs:=[]) rfl rfl rfl) after) 1)
  obtain ⟨hitActions,hitRun⟩:=browser_hit_call b s1 f w env.hitAddress 13
    env.hitBinding (by rw [(state.afterTick positive).funcs]; exact env.hitClosure)
  have savedFirst : f.locs[6]?=some (.int32 (runtimeWord first)) := by
    simp [f,applyLowFieldsFrame,applyLowEntryFrame,setLocalFrame,nZeros]
  have value:=apply_atom_value s1 f first savedFirst (memory.fetch_encoded found).2.1
  obtain ⟨valueActions,valueRun,_⟩:=browser_run_of_reduceTrans value b (hitWorld w 13)
  have body : BrowserRun b (hitActions++valueActions)
      ⟨s1,f,toEList EvalCallBody.atom,w⟩
      ⟨s1,f,[const32 (runtimeWord (AssemblyLisp.atomResult first)),.basic .return_],hitWorld w 13⟩ := by
    have composed:=browser_run_trans
      (browser_run_append hitRun (toEList applyAtomValue++[.basic .return_]))
      (browser_run_append valueRun [.basic .return_])
    simpa only [EvalCallBody.atom,applyAtomValue,toEList,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
      appendBrowserConfig,const32,hitWorld] using composed
  have wrapped:=browser_run_native (browser_run_label
    (browser_run_append (browser_run_label body 0 []) after) 1 []) caller 1
  exact ⟨_,BrowserRun.tail (browser_run_trans (BrowserRun.tail entry (.internal enter)) wrapped)
    (.internal (copy_atom_return s1 caller f (runtimeWord (AssemblyLisp.atomResult first)) after)),
    state.afterTick positive,EvaluationEffects.hit w 13⟩

/-- The same exact fetch also constructs the original ATOM source rule. -/
theorem apply_atom_source (effects : AssemblyLisp.PrimitiveEffects) {semantic : AssemblyLisp.EvalState}
    {symbol : Nat} {arguments environment first rest : Ptr}
    (kind : AssemblyLisp.builtinKind symbol=.atom)
    (found : AssemblyLisp.fetch semantic arguments=some (first,rest)) :
    AssemblyLisp.Apply effects semantic (.atom symbol) arguments environment semantic (AssemblyLisp.atomResult first) [] :=
  .atom kind found

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.builtin_atom_tag
#print axioms SectorLisp.WasmBridge.RepairedReader.apply_atom_select
#print axioms SectorLisp.WasmBridge.RepairedReader.apply_atom_value
#print axioms SectorLisp.WasmBridge.RepairedReader.apply_atom_correct
#print axioms SectorLisp.WasmBridge.RepairedReader.apply_atom_source
