import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedEvalSymbolControl

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- Full native symbol evaluation shares the lookup's concrete heap/state and finite cost.
All execution is constructed; no table, dynamic-Eval or future callee run is assumed. -/
def EvalSymbolSimulation (env : AssocRuntime) (heap : Heap) (symbol : Nat)
    (environment result : Ptr) (cost : Nat) : Prop :=
  ∀ (count fuel finish : Nat) (steps cache pending scratch : I32) (s : StoreRecord) (m : Memory)
    (caller : Frame) (b : HostBindings) (w : HostWorld),
    ReadRuntimeState env.toReadRuntime count fuel finish steps cache pending scratch s m →
    AssocMemory heap count m → Encodable (.atom symbol) → 1+cost≤fuel → caller.inst=env.inst →
    ∃ actions s' w', BrowserRun b actions
      ⟨s,caller,[const32 (runtimeWord (.atom symbol)),const32 (runtimeWord environment),.basic (.call 22)],w⟩
      ⟨s',caller,[const32 (runtimeWord result)],w'⟩ ∧
      ReadRuntimeState env.toReadRuntime count (fuel-(1+cost)) finish
        (steps+BitVec.ofNat 32 (1+cost)) cache pending scratch s' m ∧
      ScanEffects w w' [] ∧ s'.mems=s.mems ∧ AssocGlobalFrame s s'

/-- Complete native eval22 symbol path: tick, NIL/tag checks, hit1, all assoc13 recursion,
and early return through branch/function labels. No child execution obligation remains. -/
theorem eval_symbol_cost_simulation (env : AssocRuntime) {heap : Heap} {symbol : Nat}
    {environment result : Ptr} {cost : Nat} (different : symbol≠0)
    (source : AssocCost heap (.atom symbol) environment result cost) :
    EvalSymbolSimulation env heap symbol environment result cost := by
  intro count fuel finish steps cache pending scratch s m caller b w state memory encoded enough instanceEq
  have positive : 0<fuel := by omega
  let s1:=scanTickStore env.toScanRuntime s fuel steps
  let f:=evalSymbolFrame env.inst symbol environment
  let rest:=toEList evalAfterSymbol
  have state1:=state.afterTick positive
  obtain ⟨entryActions,entryRun⟩:=eval_symbol_entry env b count fuel finish steps cache pending scratch
    s m caller w symbol environment state positive instanceEq different encoded
  have enter : ReduceTuple
      (s1,caller,[.local 1 f [.label 1 [] ([.basic (.block (.result none) EvalBody.symbolBranch)]++rest)]])
      (s1,caller,[.local 1 f [.label 1 [] ([.label 0 [] (toEList EvalBody.symbolBranch)]++rest)]]) :=
    Reduce.local (reduce_label_context (reduce_append
      (Reduce.block (tn:=[]) (tm:=[]) (vs:=[]) rfl rfl rfl) rest) 1)
  obtain ⟨hitActions,hit⟩:=browser_hit_call b s1 f w env.hitAddress 1 env.hitBinding (by rw [state1.funcs]; exact env.hitClosure)
  have arguments:=eval_symbol_arguments s1 f (runtimeWord (.atom symbol)) (runtimeWord environment)
    (by simp [f,evalSymbolFrame]) (by simp [f,evalSymbolFrame])
  obtain ⟨argActions,argRun,_⟩:=browser_run_of_reduceTrans arguments b (hitWorld w 1)
  obtain ⟨childActions,s2,w2,childRun,state2,effects2,memory2,globals2⟩:=assoc_cost_simulation env source
    count (fuel-1) finish (steps+1) cache pending scratch s1 m f b (hitWorld w 1)
    state1 memory encoded (by omega) rfl
  have hitRun:=browser_run_append hit (toEList [.getLocal 0,.getLocal 1,.call 13,.return_])
  have prefixRun : BrowserRun b (hitActions++argActions) ⟨s1,f,toEList EvalBody.symbolBranch,w⟩
      ⟨s1,f,[const32 (runtimeWord (.atom symbol)),const32 (runtimeWord environment),.basic (.call 13),.basic .return_],hitWorld w 1⟩ := by
    simpa only [EvalBody.symbolBranch,toEList,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
      appendBrowserConfig,const32,hitWorld] using browser_run_trans hitRun argRun
  have body:=browser_run_trans prefixRun (browser_run_append childRun [.basic .return_])
  have wrapped:=browser_run_native (browser_run_label
    (browser_run_append (browser_run_label body 0 []) rest) 1 []) caller 1
  have returned:=BrowserRun.tail (browser_run_trans (BrowserRun.tail entryRun (.internal enter)) wrapped)
    (.internal (copy_atom_return s2 caller f (runtimeWord result) rest))
  refine ⟨_,s2,w2,returned,?_,?_,memory2,?_⟩
  · have fuelEq : fuel-1-cost=fuel-(1+cost) := by omega
    have stepsEq : steps+1+BitVec.ofNat 32 cost=steps+BitVec.ofNat 32 (1+cost) := by
      have one : (1:I32)=BitVec.ofNat 32 1 := rfl
      rw [BitVec.add_assoc,one,←BitVec.ofNat_add]
    simpa only [fuelEq,stepsEq] using state2
  · simpa only [List.nil_append] using (ScanEffects.hit w 1).trans effects2
  · intro index h3 h4
    exact (globals2 index h3 h4).trans (assoc_tick_frame env.toReadRuntime s fuel steps index h3 h4)

/-- Every original successful symbol lookup gives both the unchanged-state source Eval rule
and a finite cost for the full actual native symbol evaluation. -/
theorem eval_symbol_simulation (env : AssocRuntime) (effects : AssemblyLisp.PrimitiveEffects)
    {st : AssemblyLisp.EvalState} {symbol : Nat} {environment result : Ptr}
    (different : symbol≠0) (source : AssemblyLisp.Assoc st.data.heap (.atom symbol) environment result) :
    AssemblyLisp.Eval effects st (.atom symbol) environment st result [] ∧
    ∃ cost, EvalSymbolSimulation env st.data.heap symbol environment result cost := by
  obtain ⟨cost,budget⟩:=assoc_cost_exists source
  exact ⟨.symbol different source,cost,eval_symbol_cost_simulation env different budget⟩

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.eval_symbol_cost_simulation
#print axioms SectorLisp.WasmBridge.RepairedReader.eval_symbol_simulation
