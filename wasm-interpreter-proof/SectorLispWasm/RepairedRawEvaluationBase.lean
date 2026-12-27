import SectorLispWasm.RepairedRawPrimitives
import SectorLispWasm.RepairedNamedEvaluationBase

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- Complete actual NIL call preserves the corrected common state, including
states produced by READ; no legacy protected-fields condition is required. -/
theorem raw_nil_correct (env : EvaluatorRuntime) (bounds : ScanBounds)
    (st : AssemblyLisp.EvalState) (names : SourceNames) (fuel : Nat)
    (steps pending hits : I32) (s : StoreRecord) (m : Memory) (caller : Frame)
    (b : HostBindings) (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (environment : Ptr) (state : RawRecordEvaluationState env bounds st names fuel steps pending hits s m dynamic)
    (positive : 0<fuel) (instanceEq : caller.inst=env.inst)
    (index address : Nat) (locals : List ValueType) (rule : I32) (rest : Wasm.Expr)
    (binding : env.inst.funcs[index]?=some address)
    (closure : env.funcs[address]?=some (.funcNative env.inst (.tf [.i32,.i32] [.i32]) locals
      ([.call 6]++EvalBody.nilCheck rule++rest))) :
    ∃ actions, BrowserRun b actions
      ⟨s,caller,evaluationCall index (.atom 0) environment caller,w⟩
      ⟨scanTickStore env.toScanRuntime s fuel steps,caller,[const32 0],hitWorld w rule⟩ ∧
      RawRecordEvaluationState env bounds st names (fuel-1) (steps+1) pending hits
        (scanTickStore env.toScanRuntime s fuel steps) m dynamic ∧
      EvaluationEffects w (hitWorld w rule) [] := by
  obtain ⟨actions,run,returned⟩:=eval_nil_call env.toReadRuntime b s caller m w st.data.next
    fuel names.finish steps (BitVec.ofNat 32 st.cache.toNat) pending
    (BitVec.ofNat 32 bounds.scratch) environment index address locals rule rest
    state.runtime.toReadRuntimeState positive instanceEq binding closure
  exact ⟨actions,run,state.afterTick positive,EvaluationEffects.hit w rule⟩

/-- Actual symbol lookup retains all current source field and name facts. -/
theorem raw_symbol_correct (env : EvaluatorRuntime) (bounds : ScanBounds)
    (st : AssemblyLisp.EvalState) (names : SourceNames) (fuel : Nat)
    (steps pending hits : I32) (s : StoreRecord) (m : Memory) (caller : Frame)
    (b : HostBindings) (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (symbol : Nat) (environment result : Ptr) (cost : Nat)
    (state : RawRecordEvaluationState env bounds st names fuel steps pending hits s m dynamic)
    (different : symbol≠0) (source : AssocCost st.data.heap (.atom symbol) environment result cost)
    (encoded : Encodable (.atom symbol)) (enough : 1+cost≤fuel) (instanceEq : caller.inst=env.inst) :
    ∃ actions s' w', BrowserRun b actions
      ⟨s,caller,evaluationCall 22 (.atom symbol) environment caller,w⟩
      ⟨s',caller,[const32 (runtimeWord result)],w'⟩ ∧
      RawRecordEvaluationState env bounds st names (fuel-(1+cost))
        (steps+BitVec.ofNat 32 (1+cost)) pending hits s' m dynamic ∧
      Encodable result ∧ EvaluationEffects w w' [] := by
  obtain ⟨actions,s',w',run,returned,actual,sameMemory,frame⟩:=
    (eval_symbol_cost_simulation env.toAssocRuntime different source) st.data.next fuel names.finish steps
      (BitVec.ofNat 32 st.cache.toNat) pending (BitVec.ofNat 32 bounds.scratch) s m caller b w
      state.runtime.toReadRuntimeState state.memory.toAssocMemory encoded enough instanceEq
  exact ⟨actions,s',w',run,⟨state.runtime.afterAssoc returned frame,state.memory,state.nameMemory,
      state.pages,state.records,state.fields⟩,
    AssocMemory.resultEncoded state.memory.toAssocMemory (assoc_cost_erases source),EvaluationEffects.ofScan actual⟩

/-- Full actual QUOTE includes native field/decode calls and its dynamic hit,
while retaining the wider raw field map. The result may be a decoded
cell-valued field; no result-cell allocation premise is introduced. -/
theorem raw_quote_correct (env : EvaluatorRuntime) (bounds : ScanBounds)
    (effects : AssemblyLisp.PrimitiveEffects) (st : AssemblyLisp.EvalState) (names : SourceNames)
    (fuel : Nat) (steps pending hits : I32) (s : StoreRecord) (m : Memory) (caller : Frame)
    (b : HostBindings) (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (address : Nat) (environment arguments value tail : Ptr)
    (state : RawRecordEvaluationState env bounds st names fuel steps pending hits s m dynamic)
    (positive : 0<fuel) (instanceEq : caller.inst=env.inst)
    (found : AssemblyLisp.fetch st (.cell address)=some (.atom 12,arguments))
    (valueFound : AssemblyLisp.fetch st arguments=some (value,tail)) :
    ∃ actions s', BrowserRun b actions
      ⟨s,caller,evaluationCall 22 (.cell address) environment caller,w⟩
      ⟨s',caller,[const32 (runtimeWord value)],hitWorld w 2⟩ ∧
      RawRecordEvaluationState env bounds st names (fuel-1) (steps+1) pending (hits+1) s' m dynamic ∧
      Encodable value ∧ EvaluationEffects w (hitWorld w 2) [] := by
  obtain ⟨_,actions,run,returned,actual⟩:=eval_quote_correct env effects st fuel names.finish steps
    (BitVec.ofNat 32 st.cache.toNat) pending (BitVec.ofNat 32 bounds.scratch) hits s m caller b w
    address environment arguments value tail state.runtime state.memory positive instanceEq found valueFound
  exact ⟨actions,_,run,⟨returned,state.memory,state.nameMemory,state.pages,state.records,state.fields⟩,
    (state.memory.fetch_encoded valueFound).2.1,EvaluationEffects.ofScan actual⟩

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.raw_nil_correct
#print axioms SectorLisp.WasmBridge.RepairedReader.raw_symbol_correct
#print axioms SectorLisp.WasmBridge.RepairedReader.raw_quote_correct

