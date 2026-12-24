import SectorLispWasm.ApplyResolveLookup

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

/-- Compose the independently constructed resolve prefix with its ONE recursive
Apply induction duty and return to the original caller. The child duty is universal
at the derived actual lookup state; no lookup run or successful successor is assumed.
This is a composition lemma, not the discharged mutual interpreter theorem. -/
theorem apply_resolve_composition (env : EvaluatorRuntime) (semantic : AssemblyLisp.EvalState)
    (symbol : Nat) (arguments environment resolved result : Ptr) (lookupCost : Nat)
    (source : AssocCost semantic.data.heap (.atom symbol) environment resolved lookupCost)
    (fuel finish : Nat) (steps cache pending scratch hits : I32)
    (s : StoreRecord) (caller : Frame) (m : Memory) (b : HostBindings) (w : HostWorld)
    (state : EvaluatorState env semantic.data.next fuel finish steps cache pending scratch hits s m)
    (memory : EvalMemory semantic m) (encoded : Encodable (.atom symbol))
    (kind : AssemblyLisp.builtinKind symbol=.resolve) (enough : 1+lookupCost≤fuel)
    (instanceEq : caller.inst=env.inst) (Post : StoreRecord → HostWorld → Prop)
    (child : ∀ (sChild : StoreRecord) (wChild : HostWorld),
      EvaluatorState env semantic.data.next (fuel-(1+lookupCost)) finish
        (steps+BitVec.ofNat 32 (1+lookupCost)) cache pending scratch hits sChild m →
      Encodable resolved → EvaluationEffects w wChild [] → sChild.mems=s.mems →
      AssocGlobalFrame s sChild →
      ∃ actions sFinal wFinal, BrowserRun b actions
        ⟨sChild,applyResolveFrame env.inst symbol arguments environment,
          [const32 (runtimeWord resolved),const32 (runtimeWord arguments),
            const32 (runtimeWord environment),.basic (.call 19)],wChild⟩
        ⟨sFinal,applyResolveFrame env.inst symbol arguments environment,
          [const32 (runtimeWord result)],wFinal⟩ ∧ Post sFinal wFinal) :
    ∃ actions sFinal wFinal, BrowserRun b actions
      ⟨s,caller,[const32 (runtimeWord (.atom symbol)),const32 (runtimeWord arguments),
        const32 (runtimeWord environment),.basic (.call 19)],w⟩
      ⟨sFinal,caller,[const32 (runtimeWord result)],wFinal⟩ ∧ Post sFinal wFinal := by
  obtain ⟨prefixActions,sChild,wChild,prefixRun,childState,childEncoded,childEffects,childMemory,childFrame⟩:=
    apply_resolve_lookup env semantic symbol arguments environment resolved lookupCost source
      fuel finish steps cache pending scratch hits s caller m b w state memory encoded kind enough instanceEq
  obtain ⟨childActions,sFinal,wFinal,childRun,post⟩:=
    child sChild wChild childState childEncoded childEffects childMemory childFrame
  let f:=applyResolveFrame env.inst symbol arguments environment
  let rest:=toEList applyAfterResolve
  have wrapped:=browser_run_native (browser_run_label
    (browser_run_append (browser_run_label (browser_run_append childRun [.basic .return_]) 0 []) rest) 1 []) caller 1
  have returned:=BrowserRun.tail (browser_run_trans prefixRun wrapped)
    (.internal (copy_atom_return sFinal caller f (runtimeWord result) rest))
  exact ⟨_,sFinal,wFinal,returned,post⟩

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.apply_resolve_composition
