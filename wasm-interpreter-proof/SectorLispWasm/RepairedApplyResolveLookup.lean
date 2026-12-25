import SectorLispWasm.RepairedEvaluatorRuntime
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedApplyResolveControl
import SectorLispWasm.RepairedAssocEvaluator

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- Complete actual resolve prefix through native19/tick, anonymous/high-symbol
checks, hit10, all Assoc13 recursion and both saved argument reads. It reaches the
REAL recursive Apply19 instruction, retaining full evaluator state, encoded lookup
result, identical memory and globals outside counters, with no source I/O.
The recursive Apply itself remains a separate source-mutual-induction duty. -/
theorem apply_resolve_lookup (env : EvaluatorRuntime) (semantic : AssemblyLisp.EvalState)
    (symbol : Nat) (arguments environment resolved : Ptr) (lookupCost : Nat)
    (source : AssocCost semantic.data.heap (.atom symbol) environment resolved lookupCost)
    (fuel finish : Nat) (steps cache pending scratch hits : I32)
    (s : StoreRecord) (caller : Frame) (m : Memory) (b : HostBindings) (w : HostWorld)
    (state : EvaluatorState env semantic.data.next fuel finish steps cache pending scratch hits s m)
    (memory : EvalMemory semantic m) (encoded : Encodable (.atom symbol))
    (kind : AssemblyLisp.builtinKind symbol=.resolve) (enough : 1+lookupCost≤fuel)
    (instanceEq : caller.inst=env.inst) :
    ∃ actions s' w', BrowserRun b actions
      ⟨s,caller,[const32 (runtimeWord (.atom symbol)),const32 (runtimeWord arguments),
        const32 (runtimeWord environment),.basic (.call 19)],w⟩
      ⟨s',caller,[.local 1 (applyResolveFrame env.inst symbol arguments environment)
        [.label 1 [] ([.label 0 [] [const32 (runtimeWord resolved),const32 (runtimeWord arguments),
          const32 (runtimeWord environment),.basic (.call 19),.basic .return_]]++toEList applyAfterResolve)]],w'⟩ ∧
      EvaluatorState env semantic.data.next (fuel-(1+lookupCost)) finish
        (steps+BitVec.ofNat 32 (1+lookupCost)) cache pending scratch hits s' m ∧
      Encodable resolved ∧ EvaluationEffects w w' [] ∧ s'.mems=s.mems ∧ AssocGlobalFrame s s' := by
  let s1:=scanTickStore env.toScanRuntime s fuel steps
  let f:=applyResolveFrame env.inst symbol arguments environment
  let rest:=toEList applyAfterResolve
  have positive : 0<fuel := by omega
  obtain ⟨entryActions,entry⟩:=apply_resolve_call_prefix env semantic fuel finish steps cache pending scratch hits
    s m caller b w symbol arguments environment state positive instanceEq encoded kind
  have enter : ReduceTuple
      (s1,caller,[.local 1 f [.label 1 [] ([.basic (.block (.result none) EvalCallBody.resolve)]++rest)]])
      (s1,caller,[.local 1 f [.label 1 [] ([.label 0 [] (toEList EvalCallBody.resolve)]++rest)]]) :=
    Reduce.local (reduce_label_context (reduce_append
      (Reduce.block (tn:=[]) (tm:=[]) (vs:=[]) rfl rfl rfl) rest) 1)
  have savedFunction : f.locs[0]?=some (.int32 (runtimeWord (.atom symbol))) := by simp [f,applyResolveFrame]
  have savedArguments : f.locs[1]?=some (.int32 (runtimeWord arguments)) := by simp [f,applyResolveFrame]
  have savedEnvironment : f.locs[2]?=some (.int32 (runtimeWord environment)) := by simp [f,applyResolveFrame]
  obtain ⟨hitActions,hit⟩:=browser_hit_call b s1 f w env.hitAddress 10
    (by change env.inst.funcs[3]?=some env.hitAddress; exact env.hitBinding)
    (by rw [(state.afterTick positive).funcs]; exact env.hitClosure)
  obtain ⟨lookupArguments,lookupArgumentsRun,_⟩:=browser_run_of_reduceTrans
    (resolve_lookup_arguments s1 f symbol environment savedFunction savedEnvironment) b (hitWorld w 10)
  obtain ⟨assocActions,s',w',assocRun,final,encodedResult,effects,sameMemory,frame⟩:=
    evaluator_assoc_correct env semantic (.atom symbol) environment resolved lookupCost source
      (fuel-1) finish (steps+1) cache pending scratch hits s1 f m b (hitWorld w 10)
      (state.afterTick positive) memory encoded (by omega) rfl
  obtain ⟨applyArguments,applyArgumentsRun,_⟩:=browser_run_of_reduceTrans
    (resolve_apply_arguments s' f resolved arguments environment savedArguments savedEnvironment) b w'
  have lookup:=browser_run_trans (browser_run_append lookupArgumentsRun [.basic (.call 13)]) assocRun
  have throughLookup:=browser_run_trans
    (browser_run_append hit (toEList [.getLocal 0,.getLocal 2,.call 13])) lookup
  have prepared:=browser_run_trans (browser_run_append throughLookup (toEList [.getLocal 1,.getLocal 2])) applyArgumentsRun
  have body : BrowserRun b ((hitActions++(lookupArguments++assocActions))++applyArguments)
      ⟨s1,f,toEList EvalCallBody.resolve,w⟩
      ⟨s',f,[const32 (runtimeWord resolved),const32 (runtimeWord arguments),const32 (runtimeWord environment),
        .basic (.call 19),.basic .return_],w'⟩ := by
    simpa only [EvalCallBody.resolve,toEList,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
      List.append_assoc,const32,appendBrowserConfig] using browser_run_append prepared [.basic (.call 19),.basic .return_]
  have wrapped:=browser_run_native (browser_run_label
    (browser_run_append (browser_run_label body 0 []) rest) 1 []) caller 1
  have completed:=browser_run_trans (BrowserRun.tail entry (.internal enter)) wrapped
  have fuelEq : fuel-1-lookupCost=fuel-(1+lookupCost) := by omega
  have stepsEq : steps+1+BitVec.ofNat 32 lookupCost=steps+BitVec.ofNat 32 (1+lookupCost) := by
    rw [BitVec.add_assoc,show (1:I32)=BitVec.ofNat 32 1 from rfl,←BitVec.ofNat_add]
  rw [fuelEq,stepsEq] at final
  have observations : EvaluationEffects w w' [] := by
    simpa only [List.nil_append] using (EvaluationEffects.hit w 10).trans effects
  refine ⟨_,s',w',completed,final,encodedResult,observations,?_,?_⟩
  · exact sameMemory
  · intro index h3 h4
    exact (frame index h3 h4).trans (assoc_tick_frame env.toReadRuntime s fuel steps index h3 h4)

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.apply_resolve_lookup
