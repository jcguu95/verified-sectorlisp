import SectorLispWasm.ApplyAnonymousBinding

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

/-- Compose the derived actual binding/body prefix with ONE universal Eval child
induction duty, then return through both labels to the original caller. Pairlis,
its allocations and body refetch are proved; the Eval child remains explicit.
This is not the completed shared mutual interpreter theorem. -/
theorem apply_anonymous_composition (env : EvaluatorRuntime) (bounds : ScanBounds)
    (st : AssemblyLisp.EvalState) (out : Lisp.State) (address : Nat)
    (arguments environment tag functionTail parameters savedBodyTail extended ignored bodyTail body bodyRest : Ptr)
    (cost : Nat) (found : AssemblyLisp.fetch st (.cell address)=some (tag,functionTail))
    (tailFound : AssemblyLisp.fetch st functionTail=some (parameters,savedBodyTail))
    (binding : PairlisCost st.data parameters arguments environment out extended cost)
    (current : AssemblyLisp.fetch {st with data:=out} functionTail=some (ignored,bodyTail))
    (bodyFound : AssemblyLisp.fetch {st with data:=out} bodyTail=some (body,bodyRest))
    (fuel finish : Nat) (steps cache pending hits : I32) (s : StoreRecord) (m : Memory)
    (caller : Frame) (b : HostBindings) (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (state : EvaluatorState env st.data.next fuel finish steps cache pending (BitVec.ofNat 32 bounds.scratch) hits s m)
    (memory : EvalMemory st m) (names : ReadMemory env.toReadRuntime st.data.heap st.data.next finish dynamic m)
    (pages : ScanMemory bounds m) (layout : cellAddress env.heapLimit≤bounds.scratch)
    (capacity : out.next≤env.heapLimit) (encoded : Encodable environment)
    (enough : 1+cost≤fuel) (instanceEq : caller.inst=env.inst)
    (result : Ptr) (Post : StoreRecord → HostWorld → Prop)
    (child : ∀ (sChild : StoreRecord) (mChild : Memory) (wChild : HostWorld),
      EvaluatorState env out.next (fuel-(1+cost)) finish (steps+BitVec.ofNat 32 (1+cost)) cache pending
        (BitVec.ofNat 32 bounds.scratch) hits sChild mChild → EvalMemory {st with data:=out} mChild →
      Encodable body → Encodable extended → ReadMemory env.toReadRuntime out.heap out.next finish dynamic mChild →
      ScanMemory bounds mChild → lengthMem m≤lengthMem mChild → EvaluationEffects w wChild [] →
      PairlisStoreFrame s sChild → ScanPreserves m mChild 65536 →
      ∃ actions sFinal wFinal, BrowserRun b actions
        ⟨sChild,applyAnonymousBoundFrame env.inst address arguments environment functionTail parameters extended,
          [const32 (runtimeWord body),const32 (runtimeWord extended),.basic (.call 22)],wChild⟩
        ⟨sFinal,applyAnonymousBoundFrame env.inst address arguments environment functionTail parameters extended,
          [const32 (runtimeWord result)],wFinal⟩ ∧ Post sFinal wFinal) :
    ∃ actions sFinal wFinal, BrowserRun b actions
      ⟨s,caller,[const32 (runtimeWord (.cell address)),const32 (runtimeWord arguments),
        const32 (runtimeWord environment),.basic (.call 19)],w⟩
      ⟨sFinal,caller,[const32 (runtimeWord result)],wFinal⟩ ∧ Post sFinal wFinal := by
  obtain ⟨prefixActions,sChild,mChild,wChild,prefixRun,childState,childMemory,bodyEncoded,extendedEncoded,
      childNames,childPages,growth,childEffects,childFrame,childBytes⟩:=
    apply_anonymous_binding env bounds st out address arguments environment tag functionTail parameters savedBodyTail
      extended ignored bodyTail body bodyRest cost found tailFound binding current bodyFound fuel finish
      steps cache pending hits s m caller b w dynamic state memory names pages layout capacity encoded enough instanceEq
  obtain ⟨childActions,sFinal,wFinal,childRun,post⟩:=
    child sChild mChild wChild childState childMemory bodyEncoded extendedEncoded childNames childPages
      growth childEffects childFrame childBytes
  let f:=applyAnonymousBoundFrame env.inst address arguments environment functionTail parameters extended
  let rest:=toEList applyAfterAnonymous
  have wrapped:=browser_run_native (browser_run_label
    (browser_run_append (browser_run_label (browser_run_append childRun [.basic .return_]) 0 []) rest) 1 []) caller 1
  have returned:=BrowserRun.tail (browser_run_trans prefixRun wrapped)
    (.internal (copy_atom_return sFinal caller f (runtimeWord result) rest))
  exact ⟨_,sFinal,wFinal,returned,post⟩

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.apply_anonymous_composition
