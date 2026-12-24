import SectorLispWasm.ReadSourceResources
import SectorLispWasm.EvaluatorReadState

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

/-- Source induction and actual reader memory/growth derive every allocated-cell
fetch invariant. Final physical capacity follows from the EXISTING entry scratch capacity,
source heap limit and physical layout; it is not an assumed successful successor. -/
theorem ReaderInputs.afterReadHeap {env : ReadRuntime} {bounds : ScanBounds}
    {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    {s : StoreRecord} {caller : Frame} {m m' : Memory} {w : HostWorld} {fuel : Nat} {steps : I32}
    {dynamic dynamic' : List (Nat × List X86.Byte)}
    (inputs : ReaderInputs env bounds st out cost s caller m w fuel steps dynamic)
    (memory : EvalMemory st.eval m)
    (source : ReadCost browserReaderContext (readRawState st) out value events cost)
    (names : ReaderMemory env out dynamic' m') (growth : lengthMem m≤lengthMem m') :
    AssocMemory out.eval.data.heap out.eval.data.next m' ∧ Encodable value ∧
      out.eval.atomicFields=st.eval.atomicFields := by
  obtain ⟨invariant,encoded,atomic⟩:=inputs.resetSourceResult memory source
  refine ⟨⟨names.memory.heap,invariant.domain,inputs.cellEncoding,?_,?_,invariant.children⟩,encoded,atomic⟩
  · intro index before
    have heap:=inputs.heapSpace
    have layout:=inputs.limits.heapLayout
    have address:=bounds.addressBound
    unfold cellAddress at layout ⊢; omega
  · intro index before
    have heap:=inputs.heapSpace
    have layout:=inputs.limits.heapLayout
    have below : cellAddress index+8≤bounds.scratch := by unfold cellAddress at layout ⊢; omega
    exact Nat.le_trans below (Nat.le_trans inputs.scratchCapacity growth)

/-- Complete actual native31 now also retains the common allocated-cell memory
representation and derives its returned pointer encoding and unchanged SOURCE atomic map.
The physical atomic halfword representation still requires a separate memory-frame proof. -/
theorem evaluator_read_heap_correct (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    (source : ReadCost browserReaderContext (readRawState st) out value events cost)
    (s : StoreRecord) (caller : Frame) (m : Memory) (w : HostWorld) (fuel : Nat) (steps hits : I32)
    (dynamic : List (Nat × List X86.Byte))
    (state : EvaluatorState env st.eval.data.next fuel st.finish steps
      (BitVec.ofNat 32 st.eval.cache.toNat) (extendedByte st.pending) (BitVec.ofNat 32 bounds.scratch) hits s m)
    (memory : EvalMemory st.eval m)
    (inputs : ReaderInputs env.toReadRuntime bounds st out cost s caller m w fuel steps dynamic) :
    ∃ actions s' m' w' dynamic' consumed,
      BrowserRun b actions ⟨s,caller,[.basic (.call 31)],w⟩
        ⟨s',caller,[const32 (runtimeWord value)],w'⟩ ∧
      EvaluatorState env out.eval.data.next (fuel-cost) out.finish (steps+BitVec.ofNat 32 cost)
        (BitVec.ofNat 32 out.eval.cache.toNat) (extendedByte out.pending) (BitVec.ofNat 32 bounds.scratch) hits s' m' ∧
      AssocMemory out.eval.data.heap out.eval.data.next m' ∧ Encodable value ∧
      out.eval.atomicFields=st.eval.atomicFields ∧
      ReaderMemory env.toReadRuntime out dynamic' m' ∧ ScanMemory bounds m' ∧ lengthMem m≤lengthMem m' ∧
      ReadSourceEffects browserReaderContext (readRawState st) out events consumed ∧
      ScanEffects w w' ((readRawState st).eval.world.keys.take consumed) ∧ ScanInput w' out.eval.world.keys ∧
      ReaderStoreFrame s s' ∧ ScanPreserves m m' st.finish := by
  obtain ⟨actions,s',m',w',dynamic',consumed,run,result,names,pages,growth,sourceEffects,effects,input',frame,bytesFrame⟩:=
    evaluator_read_correct env bounds b source s caller m w fuel steps hits dynamic state inputs
  obtain ⟨heap,encoded,atomic⟩:=inputs.afterReadHeap memory source names growth
  exact ⟨actions,s',m',w',dynamic',consumed,run,result,heap,encoded,atomic,names,pages,growth,
    sourceEffects,effects,input',frame,bytesFrame⟩

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.ReaderInputs.afterReadHeap
#print axioms SectorLisp.WasmBridge.evaluator_read_heap_correct
