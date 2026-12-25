import SectorLispWasm.RepairedEvaluatorRuntime
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedApplyLateControl

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

def applyEqValue : Wasm.Expr := [.getLocal 6,.getLocal 8,.relop .i32 (.i .eq),
  .if_ (.result (some .i32)) [.const (.int32 4)] [.const (.int32 0)]]

/-- Both saved pointer locals, the real i32 equality and typed result block yield
exactly the original source eqResult for every pair of encodable pointers. -/
theorem apply_eq_value (s : StoreRecord) (f : Frame) (first second : Ptr)
    (savedFirst : f.locs[6]?=some (.int32 (runtimeWord first)))
    (savedSecond : f.locs[8]?=some (.int32 (runtimeWord second)))
    (firstEncoded : Encodable first) (secondEncoded : Encodable second) :
    ReduceTrans (s,f,toEList applyEqValue) (s,f,[const32 (runtimeWord (AssemblyLisp.eqResult first second))]) := by
  let branch : AdministrativeInstruction:=.basic (.if_ (.result (some .i32)) [.const (.int32 4)] [.const (.int32 0)])
  have firstRead : ReduceTuple (s,f,toEList applyEqValue)
      (s,f,[const32 (runtimeWord first),.basic (.getLocal 8),.basic (.relop .i32 (.i .eq)),branch]) :=
    reduce_append (Reduce.getLocal savedFirst) [.basic (.getLocal 8),.basic (.relop .i32 (.i .eq)),branch]
  have secondRead : ReduceTuple
      (s,f,[const32 (runtimeWord first),.basic (.getLocal 8),.basic (.relop .i32 (.i .eq)),branch])
      (s,f,[const32 (runtimeWord first),const32 (runtimeWord second),.basic (.relop .i32 (.i .eq)),branch]) :=
    reduce_context (Reduce.getLocal savedSecond) [const32 (runtimeWord first)] [.basic (.relop .i32 (.i .eq)),branch] rfl
  have compare : ReduceTuple
      (s,f,[const32 (runtimeWord first),const32 (runtimeWord second),.basic (.relop .i32 (.i .eq)),branch])
      (s,f,[const32 (wasmBool (decide (first=second))),branch]) :=
    reduce_append (eq_machine_step firstEncoded secondEncoded s f) [branch]
  have tested : ReduceTrans (s,f,toEList applyEqValue) (s,f,[const32 (wasmBool (decide (first=second))),branch]) :=
    .tail (.tail (.tail .refl firstRead) secondRead) compare
  by_cases same : first=second
  · have select : ReduceTuple (s,f,[const32 (wasmBool (decide (first=second))),branch])
        (s,f,[.basic (.block (.result (some .i32)) [.const (.int32 4)])]) := by
      simpa [same,wasmBool,branch,Int.one,Int.zero,ReduceTuple,const32] using
        (Reduce.simple (.ifTrue (n:=(1:I32)) (tf:=.result (some .i32))
          (e1s:=[.const (.int32 4)]) (e2s:=[.const (.int32 0)]) (by decide)))
    have block : ReduceTrans (s,f,[.basic (.block (.result (some .i32)) [.const (.int32 4)])])
        (s,f,[const32 4]) := value_block_execution .refl
    simpa only [ReduceTrans,ReduceTuple,AssemblyLisp.eqResult,same,ite_true,AssemblyLisp.truth,runtimeWord,
      SlispCompiler.pointerWord,BitVec.ofNat_eq_ofNat] using (tested.tail select).trans block
  · have select : ReduceTuple (s,f,[const32 (wasmBool (decide (first=second))),branch])
        (s,f,[.basic (.block (.result (some .i32)) [.const (.int32 0)])]) := by
      simpa [same,wasmBool,branch,Int.one,Int.zero,ReduceTuple,const32] using
        (Reduce.simple (.ifFalse (n:=(0:I32)) (tf:=.result (some .i32))
          (e1s:=[.const (.int32 4)]) (e2s:=[.const (.int32 0)]) rfl))
    have block : ReduceTrans (s,f,[.basic (.block (.result (some .i32)) [.const (.int32 0)])])
        (s,f,[const32 0]) := value_block_execution .refl
    simpa only [ReduceTrans,ReduceTuple,AssemblyLisp.eqResult,same,ite_false,runtimeWord,SlispCompiler.pointerWord,
      BitVec.ofNat_eq_ofNat] using (tested.tail select).trans block

/-- Complete actual native Apply19 EQ for EVERY original EQ interval symbol.
Both argument fetches, all dispatch checks, hit11, real equality, typed result and
normal native return are constructed. Source result/state/memory and one tick are exact. -/
theorem apply_eq_correct (env : EvaluatorRuntime) (semantic : AssemblyLisp.EvalState)
    (fuel finish : Nat) (steps cache pending scratch hits : I32) (s : StoreRecord) (m : Memory)
    (caller : Frame) (b : HostBindings) (w : HostWorld) (symbol : Nat)
    (arguments environment first rest second tail : Ptr)
    (state : EvaluatorState env semantic.data.next fuel finish steps cache pending scratch hits s m)
    (memory : EvalMemory semantic m) (positive : 0<fuel) (instanceEq : caller.inst=env.inst)
    (kind : AssemblyLisp.builtinKind symbol=.eq)
    (found : AssemblyLisp.fetch semantic arguments=some (first,rest))
    (secondFound : AssemblyLisp.fetch semantic rest=some (second,tail)) :
    ∃ actions, BrowserRun b actions
      ⟨s,caller,[const32 (runtimeWord (.atom symbol)),const32 (runtimeWord arguments),
        const32 (runtimeWord environment),.basic (.call 19)],w⟩
      ⟨scanTickStore env.toScanRuntime s fuel steps,caller,
        [const32 (runtimeWord (AssemblyLisp.eqResult first second))],hitWorld w 11⟩ ∧
      EvaluatorState env semantic.data.next (fuel-1) finish (steps+1) cache pending scratch hits
        (scanTickStore env.toScanRuntime s fuel steps) m ∧ EvaluationEffects w (hitWorld w 11) [] := by
  let s1:=scanTickStore env.toScanRuntime s fuel steps
  let f:=applyLateFrame env.inst symbol arguments environment first rest second
  have entered:=apply_late_call_prefix env semantic fuel finish steps cache pending scratch hits s m caller symbol .eq
    arguments environment first rest second tail state memory positive instanceEq kind (.inr rfl) found secondFound
  have function : f.locs[0]?=some (.int32 (runtimeWord (.atom symbol))) := by
    simp only [f,applyLateFrame,setLocalFrame_other _ 8 0 _ (by decide),applyLowFieldsFrame,
      setLocalFrame_other _ 7 0 _ (by decide),setLocalFrame_other _ 6 0 _ (by decide)]
    simp [applyLowEntryFrame]
  have selected:=apply_eq_select s1 f symbol function kind
  obtain ⟨entryActions,entry,_⟩:=browser_run_of_reduceTrans
    (entered.trans (reduceTrans_native_context selected caller 1)) b w
  obtain ⟨hitActions,hitRun⟩:=browser_hit_call b s1 f w env.hitAddress 11
    env.hitBinding (by rw [(state.afterTick positive).funcs]; exact env.hitClosure)
  have savedFirst : f.locs[6]?=some (.int32 (runtimeWord first)) := by
    simp [f,applyLateFrame,applyLowFieldsFrame,applyLowEntryFrame,setLocalFrame,nZeros]
  have savedSecond : f.locs[8]?=some (.int32 (runtimeWord second)) := by
    simp [f,applyLateFrame,applyLowFieldsFrame,applyLowEntryFrame,setLocalFrame,nZeros]
  have value:=apply_eq_value s1 f first second savedFirst savedSecond
    (memory.fetch_encoded found).2.1 (memory.fetch_encoded secondFound).2.1
  obtain ⟨valueActions,valueRun,_⟩:=browser_run_of_reduceTrans value b (hitWorld w 11)
  have body : BrowserRun b (hitActions++valueActions)
      ⟨s1,f,toEList (EvalCallBody.apply.drop 45),w⟩
      ⟨s1,f,[const32 (runtimeWord (AssemblyLisp.eqResult first second))],hitWorld w 11⟩ := by
    have composed:=browser_run_trans (browser_run_append hitRun (toEList applyEqValue)) valueRun
    simpa only [EvalCallBody.apply,applyEqValue,toEList,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
      appendBrowserConfig,const32,hitWorld,List.drop] using composed
  have returned:=browser_native_return b s1 s1 caller f f w (hitWorld w 11) _ _
    (runtimeWord (AssemblyLisp.eqResult first second)) body
  exact ⟨_,browser_run_trans entry returned,state.afterTick positive,EvaluationEffects.hit w 11⟩

/-- The same two original source fetches give the original EQ Apply rule. -/
theorem apply_eq_source (effects : AssemblyLisp.PrimitiveEffects) {semantic : AssemblyLisp.EvalState}
    {symbol : Nat} {arguments environment first rest second tail : Ptr}
    (kind : AssemblyLisp.builtinKind symbol=.eq)
    (found : AssemblyLisp.fetch semantic arguments=some (first,rest))
    (secondFound : AssemblyLisp.fetch semantic rest=some (second,tail)) :
    AssemblyLisp.Apply effects semantic (.atom symbol) arguments environment semantic (AssemblyLisp.eqResult first second) [] :=
  .eq kind found secondFound

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.apply_eq_value
#print axioms SectorLisp.WasmBridge.RepairedReader.apply_eq_correct
#print axioms SectorLisp.WasmBridge.RepairedReader.apply_eq_source
