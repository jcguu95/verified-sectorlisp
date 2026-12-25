import SectorLispWasm.RepairedEvaluatorRuntime
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedReadValueResetCorrect

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- The proved complete reader frame restores both evaluator-specific globals,
while the actual final reader state supplies all changed counters, heap and cache fields. -/
theorem EvaluatorState.afterRead {env : EvaluatorRuntime} {count fuel finish count' fuel' finish' : Nat}
    {steps cache pending scratch steps' cache' pending' hits : I32} {s s' : StoreRecord} {m m' : Memory}
    (state : EvaluatorState env count fuel finish steps cache pending scratch hits s m)
    (result : ReadRuntimeState env.toReadRuntime count' fuel' finish' steps' cache' pending' scratch s' m')
    (frame : ReaderStoreFrame s s') :
    EvaluatorState env count' fuel' finish' steps' cache' pending' scratch hits s' m' := by
  refine ⟨result,?_,?_⟩
  · rw [frame 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact state.initialLookup
  · rw [frame 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact state.dynamicLookup

/-- Every finite original READ at the actual raw-byte boundary constructs native31,
all scanner/object/list children and caller return, now with the FULL evaluator post-state.
No successor store, child execution or final evaluator frame is assumed. -/
theorem evaluator_read_correct (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    (source : ReadCost browserReaderContext (readRawState st) out value events cost)
    (s : StoreRecord) (caller : Frame) (m : Memory) (w : HostWorld) (fuel : Nat) (steps hits : I32)
    (dynamic : List (Nat × List X86.Byte))
    (state : EvaluatorState env st.eval.data.next fuel st.finish steps
      (BitVec.ofNat 32 st.eval.cache.toNat) (extendedByte st.pending) (BitVec.ofNat 32 bounds.scratch) hits s m)
    (inputs : ReaderInputs env.toReadRuntime bounds st out cost s caller m w fuel steps dynamic) :
    ∃ actions s' m' w' dynamic' consumed,
      BrowserRun b actions ⟨s,caller,[.basic (.call 31)],w⟩
        ⟨s',caller,[const32 (runtimeWord value)],w'⟩ ∧
      EvaluatorState env out.eval.data.next (fuel-cost) out.finish (steps+BitVec.ofNat 32 cost)
        (BitVec.ofNat 32 out.eval.cache.toNat) (extendedByte out.pending) (BitVec.ofNat 32 bounds.scratch) hits s' m' ∧
      ReaderMemory env.toReadRuntime out dynamic' m' ∧ ScanMemory bounds m' ∧ lengthMem m≤lengthMem m' ∧
      ReadSourceEffects browserReaderContext (readRawState st) out events consumed ∧
      ScanEffects w w' ((readRawState st).eval.world.keys.take consumed) ∧ ScanInput w' out.eval.world.keys ∧
      ReaderStoreFrame s s' ∧ ScanPreserves m m' st.finish := by
  obtain ⟨actions,s',m',w',dynamic',consumed,run,result,memory',pages',growth,sourceEffects,effects,input',frame,bytesFrame⟩:=
    read_value_reset_cost_simulation env.toReadRuntime bounds b source s caller m w fuel steps dynamic inputs
  exact ⟨actions,s',m',w',dynamic',consumed,run,state.afterRead result frame,
    memory',pages',growth,sourceEffects,effects,input',frame,bytesFrame⟩

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.EvaluatorState.afterRead
#print axioms SectorLisp.WasmBridge.RepairedReader.evaluator_read_correct
