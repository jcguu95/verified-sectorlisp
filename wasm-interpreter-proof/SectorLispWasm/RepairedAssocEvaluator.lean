import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedEvaluatorRuntime
import SectorLispWasm.EvaluationEffects

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- A successful source lookup returns an encoded stored child from the actual
allocated heap. This is derived from source cells, not an assumed result guard. -/
theorem AssocMemory.resultEncoded {heap : Heap} {count : Nat} {m : Memory}
    (memory : AssocMemory heap count m) {key environment result : Ptr}
    (source : AssemblyLisp.Assoc heap key environment result) : Encodable result := by
  induction source with
  | hit envFetch bindingFetch =>
    obtain ⟨_,_,_,_,_,_,encoded⟩:=memory.fetch_cell bindingFetch
    exact encoded
  | miss envFetch bindingFetch different child ih => exact ih

/-- The proved lookup frame retains both evaluator-specific globals as well as
reader state. No future full evaluator state is a premise. -/
theorem EvaluatorState.afterAssoc {env : EvaluatorRuntime} {count fuel fuel' finish : Nat}
    {steps steps' cache pending scratch hits : I32} {s s' : StoreRecord} {m : Memory}
    (state : EvaluatorState env count fuel finish steps cache pending scratch hits s m)
    (result : ReadRuntimeState env.toReadRuntime count fuel' finish steps' cache pending scratch s' m)
    (frame : AssocGlobalFrame s s') :
    EvaluatorState env count fuel' finish steps' cache pending scratch hits s' m := by
  refine ⟨result,?_,?_⟩
  · rw [frame 0 (by decide) (by decide)]; exact state.initialLookup
  · rw [frame 11 (by decide) (by decide)]; exact state.dynamicLookup

/-- Complete native Assoc13 and every miss/hit child, with full evaluator state,
encoded result, identical linear memory/globals outside counters and no source I/O. -/
theorem evaluator_assoc_correct (env : EvaluatorRuntime) (semantic : AssemblyLisp.EvalState)
    (key environment result : Ptr) (cost : Nat)
    (source : AssocCost semantic.data.heap key environment result cost)
    (fuel finish : Nat) (steps cache pending scratch hits : I32)
    (s : StoreRecord) (caller : Frame) (m : Memory) (b : HostBindings) (w : HostWorld)
    (state : EvaluatorState env semantic.data.next fuel finish steps cache pending scratch hits s m)
    (memory : EvalMemory semantic m) (encoded : Encodable key) (enough : cost≤fuel)
    (instanceEq : caller.inst=env.inst) :
    ∃ actions s' w', BrowserRun b actions
      ⟨s,caller,[const32 (runtimeWord key),const32 (runtimeWord environment),.basic (.call 13)],w⟩
      ⟨s',caller,[const32 (runtimeWord result)],w'⟩ ∧
      EvaluatorState env semantic.data.next (fuel-cost) finish (steps+BitVec.ofNat 32 cost)
        cache pending scratch hits s' m ∧ Encodable result ∧ EvaluationEffects w w' [] ∧
      s'.mems=s.mems ∧ AssocGlobalFrame s s' := by
  obtain ⟨actions,s',w',run,returned,effects,sameMemory,frame⟩:=
    (assoc_cost_simulation env.toAssocRuntime source) semantic.data.next fuel finish steps cache pending scratch
      s m caller b w state.toReadRuntimeState memory.toAssocMemory encoded enough instanceEq
  exact ⟨actions,s',w',run,state.afterAssoc returned frame,
    AssocMemory.resultEncoded memory.toAssocMemory (assoc_cost_erases source),EvaluationEffects.ofScan effects,sameMemory,frame⟩

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.AssocMemory.resultEncoded
#print axioms SectorLisp.WasmBridge.RepairedReader.EvaluatorState.afterAssoc
#print axioms SectorLisp.WasmBridge.RepairedReader.evaluator_assoc_correct
