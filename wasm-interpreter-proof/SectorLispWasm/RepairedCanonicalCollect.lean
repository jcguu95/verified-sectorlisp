import SectorLispWasm.RepairedCopyExistence
import SectorLispWasm.RepairedEvaluationPrefix
import SectorLispWasm.RepairedInitializedEvaluator

namespace SectorLisp.WasmBridge.RepairedReader.CanonicalGc
open Wasm SlispCompiler.Wasm

/-- Construct canonical GC source certificates and the actual full evaluator
collector result from current represented state. No collected SOURCE result,
copy result, future machine execution or GC compatibility certificate is an input.
Ordered representation and finite copied-tree space/fuel remain explicit. -/
theorem collect {env : EvaluatorRuntime} {bounds : ScanBounds}
    (profile : EvaluatorCopyProfile env) (maximum : profile.runtime.maxPages=bounds.maxPages)
    {st : AssemblyLisp.EvalState} {fuel finish mark : Nat} {p : Ptr} {v : Value}
    {ceiling : EvaluationCeiling} {steps pending hits : I32} {s : StoreRecord} {m : Memory}
    {caller : Frame} {w : HostWorld} {dynamic : List (Nat × List X86.Byte)}
    (inputs : EvaluationInputs env bounds st [] (1+3*v.cells) ceiling fuel finish steps pending hits s caller m w dynamic)
    (ordered : HeapOrdered st.data.heap) (order : mark≤st.data.next) (encoded : Encodable p)
    (represented : Represents st.data.heap p v) (capacity : st.data.next+v.cells≤ceiling.heap)
    (b : HostBindings) (address : Nat) (binding : profile.runtime.inst.funcs[16]?=some address)
    (closure : profile.runtime.funcs[address]?=some
      (.funcNative profile.runtime.inst (.tf [.i32,.i32] [.i32]) [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body)) :
    ∃ out next root cost actions s' m' w',
      SourceGcCompatibility ceiling mark st p out next root ∧
      HeapCollectCost mark st.data.heap st.data.next p out next root cost ∧
      C.HeapCollect mark st.data.heap st.data.next p out next root ∧ Represents out root v ∧
      cost=1+3*(next-mark) ∧ cost≤1+3*v.cells ∧ next≤mark+v.cells ∧
      BrowserRun b actions ⟨s,caller,[const32 (BitVec.ofNat 32 mark),const32 (runtimeWord p),.basic (.call 16)],w⟩
        ⟨s',caller,[const32 (runtimeWord root)],w'⟩ ∧
      EvaluationState env bounds (AssemblyLisp.collect st out next) (fuel-cost) finish
        (steps+BitVec.ofNat 32 cost) pending hits s' m' dynamic ∧ Encodable root ∧
      lengthMem m≤lengthMem m' ∧ EvaluationEffects w w' [] ∧ ScanInput w' st.world.keys := by
  have fresh : Fresh st.data.heap st.data.next := by
    intro index after
    exact AssocMemory.fresh inputs.state.memory.toAssocMemory index after
  obtain ⟨out,next,root,cost,compatible,costed,original,lower,upper,ticks,budget⟩:=
    source_exists represented fresh ordered mark order ceiling capacity
  have small : EvaluationInputs env bounds st [] cost ceiling fuel finish steps pending hits s caller m w dynamic :=
    inputs.tracePrefix (first:=[]) (second:=[]) budget
  obtain ⟨actions,s',m',w',run,state,rootValid,growth,effects,input⟩:=
    collect_source_simulation profile maximum small compatible.collected costed ordered order encoded represented capacity
      b address binding closure
  exact ⟨out,next,root,cost,actions,s',m',w',compatible,costed,original,
    car_first_preserves_value compatible.collected represented ordered order,ticks,budget,upper,
    run,state,rootValid,growth,effects,input⟩

/-- The actual repaired browser profiles discharge every collector closure and
declared-memory binding; source shape/resource invariants remain explicit. -/
theorem current (options : SectorLisp.WasmBridge.BrowserWarmup.Options)
    (maxToken : Nat) (fits : maxToken<32768)
    {st : AssemblyLisp.EvalState} {fuel finish mark : Nat} {p : Ptr} {v : Value}
    {ceiling : EvaluationCeiling} {steps pending hits : I32} {s : StoreRecord} {m : Memory}
    {caller : Frame} {w : HostWorld} {dynamic : List (Nat × List X86.Byte)}
    (inputs : EvaluationInputs (Profiles.evaluator options).toEvaluatorRuntime
      (InitializedEvaluator.bounds options maxToken fits) st [] (1+3*v.cells) ceiling
      fuel finish steps pending hits s caller m w dynamic)
    (ordered : HeapOrdered st.data.heap) (order : mark≤st.data.next) (encoded : Encodable p)
    (represented : Represents st.data.heap p v) (capacity : st.data.next+v.cells≤ceiling.heap)
    (b : HostBindings) :
    ∃ out next root cost actions s' m' w',
      SourceGcCompatibility ceiling mark st p out next root ∧
      C.HeapCollect mark st.data.heap st.data.next p out next root ∧ Represents out root v ∧
      cost=1+3*(next-mark) ∧ cost≤1+3*v.cells ∧
      BrowserRun b actions ⟨s,caller,[const32 (BitVec.ofNat 32 mark),const32 (runtimeWord p),.basic (.call 16)],w⟩
        ⟨s',caller,[const32 (runtimeWord root)],w'⟩ ∧
      EvaluationState (Profiles.evaluator options).toEvaluatorRuntime
        (InitializedEvaluator.bounds options maxToken fits) (AssemblyLisp.collect st out next)
        (fuel-cost) finish (steps+BitVec.ofNat 32 cost) pending hits s' m' dynamic ∧
      Encodable root ∧ lengthMem m≤lengthMem m' ∧ EvaluationEffects w w' [] ∧ ScanInput w' st.world.keys := by
  obtain ⟨out,next,root,cost,actions,s',m',w',compatible,costed,original,value,ticks,budget,upper,
    run,state,rootValid,growth,effects,input⟩:=collect (Profiles.copyProfile options) rfl inputs ordered order encoded
      represented capacity b 16 (Profiles.collector_binding options).1 (Profiles.collector_binding options).2
  exact ⟨out,next,root,cost,actions,s',m',w',compatible,original,value,ticks,budget,run,state,rootValid,growth,effects,input⟩

end SectorLisp.WasmBridge.RepairedReader.CanonicalGc
#print axioms SectorLisp.WasmBridge.RepairedReader.CanonicalGc.collect
#print axioms SectorLisp.WasmBridge.RepairedReader.CanonicalGc.current
