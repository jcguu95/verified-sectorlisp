import SectorLispWasm.RepairedEvaluatorRuntime
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedEvalCellControl

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- Full actual eval22 QUOTE invocation, not just the dynamic procedure: tick, nonzero
and cell tag checks, addr9, saved index/static skip, dynamic21, hit2 and original caller return.
All executions are constructed from the original two fetch premises and concrete state. -/
theorem eval_quote_correct (env : EvaluatorRuntime) (effects : AssemblyLisp.PrimitiveEffects)
    (st : AssemblyLisp.EvalState) (fuel finish : Nat) (steps cache pending scratch hits : I32)
    (s : StoreRecord) (m : Memory) (caller : Frame) (b : HostBindings) (w : HostWorld)
    (index : Nat) (environment arguments value tail : Ptr)
    (state : EvaluatorState env st.data.next fuel finish steps cache pending scratch hits s m)
    (memory : EvalMemory st m) (positive : 0<fuel) (instanceEq : caller.inst=env.inst)
    (node : AssemblyLisp.fetch st (.cell index)=some (.atom 12,arguments))
    (found : AssemblyLisp.fetch st arguments=some (value,tail)) :
    AssemblyLisp.Eval effects st (.cell index) environment st value [] ∧
    ∃ actions, BrowserRun b actions
      ⟨s,caller,[const32 (runtimeWord (.cell index)),const32 (runtimeWord environment),.basic (.call 22)],w⟩
      ⟨writeGlobal (scanTickStore env.toScanRuntime s fuel steps) 11
        {env.dynamicTemplate with val:=.int32 hits} (.int32 (hits+1)),caller,[const32 (runtimeWord value)],hitWorld w 2⟩ ∧
    EvaluatorState env st.data.next (fuel-1) finish (steps+1) cache pending scratch (hits+1)
      (writeGlobal (scanTickStore env.toScanRuntime s fuel steps) 11
        {env.dynamicTemplate with val:=.int32 hits} (.int32 (hits+1))) m ∧
    ScanEffects w (hitWorld w 2) [] := by
  refine ⟨.quoted node found,?_⟩
  let f:=evalCellFrame env.inst index environment
  let ready:=setLocalFrame f 2 (.int32 (copyIndex (runtimeWord (.cell index))))
  let s1:=scanTickStore env.toScanRuntime s fuel steps
  let s2:=writeGlobal s1 11 {env.dynamicTemplate with val:=.int32 hits} (.int32 (hits+1))
  have state1:=state.afterTick positive
  have native:=read_native_tick_entry state.toReadRuntimeState positive caller instanceEq 22 env.evalAddress [.i32,.i32] [.i32]
    [.int32 (runtimeWord (.cell index)),.int32 (runtimeWord environment)]
    (EvalBody.nilCheck 0++EvalBody.evalRest) env.evalBinding env.evalClosure rfl
  have entered : ReduceTrans
      (s,caller,[const32 (runtimeWord (.cell index)),const32 (runtimeWord environment),.basic (.call 22)])
      (s1,caller,[.local 1 f [.label 1 [] (toEList (EvalBody.nilCheck 0++EvalBody.evalRest))]]) := by
    simpa [s1,f,vToEList,nZeros,evalCellFrame,const32,Int.zero,bitzero] using native
  obtain ⟨entryActions,entryRun,_⟩:=browser_run_of_reduceTrans entered b w
  have cell:=eval_cell_after_tick env st (fuel-1) finish (steps+1) cache pending scratch hits s1 m index
    environment (.atom 12) arguments state1 memory node
  obtain ⟨cellActions,cellRun,_⟩:=browser_run_of_reduceTrans cell b w
  obtain ⟨quoteActions,quoteRun,state2,observations⟩:=dynamic_quote_correct env st (fuel-1) finish
    (steps+1) cache pending scratch hits s1 m ready b w (.cell index) environment arguments value tail
    state1 memory (by simp [ready,f,setLocalFrame,evalCellFrame]) node found
  have body:=browser_run_trans cellRun quoteRun
  have returned:=browser_native_return b s1 s2 caller f ready w (hitWorld w 2) _ _ (runtimeWord value) body
  exact ⟨_,browser_run_trans entryRun returned,state2,observations⟩

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.eval_quote_correct
