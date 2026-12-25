import SectorLispWasm.RepairedEvaluatorRuntime
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.ReadSourceInvariant
import SectorLispWasm.RepairedReadValueResetCorrect

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- The real builtin-name representation bounds EVERY source offset, not only canonical names. -/
theorem InternNamesStored.offsetsEncoded {m : Memory} {start : Nat} {records : List (Nat × List X86.Byte)}
    (stored : InternNamesStored m start records) :
    ∀ symbol name, (symbol,name)∈records → symbol<32768 := by
  induction records generalizing start with
  | nil => intro symbol name member; simp at member
  | cons record records ih =>
    rcases record with ⟨offset,candidate⟩
    intro symbol name member
    rcases List.mem_cons.mp member with equal | later
    · cases equal
      have bound:=(stored.names 0 offset candidate rfl).2.2; omega
    · exact ih stored.tail symbol name later

/-- Contiguous dynamic-name representation also bounds every existing source offset. -/
theorem InternDynamicStored.offsetsEncoded {m : Memory} {offset finish : Nat}
    {records : List (Nat × List X86.Byte)} (stored : InternDynamicStored m offset finish records) :
    ∀ symbol name, (symbol,name)∈records → symbol<32768 := by
  induction stored with
  | nil => intro symbol name member; simp at member
  | cons offset finish candidate records stored nonzero atom tail ih =>
    intro symbol name member
    rcases List.mem_cons.mp member with equal | later
    · cases equal; omega
    · exact ih symbol name later

/-- The existing actual reader/evaluator memory views supply the INITIAL source invariant. -/
theorem ReaderMemory.sourceInvariant {env : ReadRuntime} {st : AssemblyReader.ReaderState}
    {dynamic : List (Nat × List X86.Byte)} {m : Memory}
    (memory : ReaderMemory env st dynamic m) (evalMemory : EvalMemory st.eval m) :
    ReaderSourceInvariant st := by
  refine ⟨evalMemory.domain,evalMemory.children,?_⟩
  intro symbol name member
  rw [memory.records] at member
  exact memory.memory.dynamicNames.offsetsEncoded symbol name member

/-- Final SOURCE heap capacity and the physical heap/scratch layout derive all pointer widths. -/
theorem ReaderInputs.cellEncoding {env : ReadRuntime} {bounds : ScanBounds}
    {st out : AssemblyReader.ReaderState} {cost : Nat} {s : StoreRecord} {caller : Frame}
    {m : Memory} {w : HostWorld} {fuel : Nat} {steps : I32} {dynamic : List (Nat × List X86.Byte)}
    (inputs : ReaderInputs env bounds st out cost s caller m w fuel steps dynamic) :
    ∀ index, index<out.eval.data.next → Encodable (.cell index) := by
  intro index before
  have heap:=inputs.heapSpace
  have layout:=inputs.limits.heapLayout
  have address:=bounds.addressBound
  unfold cellAddress at layout
  change 32768+4*index<4294967296; omega

/-- Raw pending reset retains every pure INITIAL source invariant. -/
theorem ReaderSourceInvariant.raw {st : AssemblyReader.ReaderState} (invariant : ReaderSourceInvariant st) :
    ReaderSourceInvariant (readRawState st) :=
  ⟨invariant.domain,invariant.children,invariant.names⟩

/-- Source invariant, result encoding and unchanged atomic-field map are derived from
original finite READ and existing entry resources, without any future representation premise. -/
theorem ReaderInputs.resetSourceResult {env : ReadRuntime} {bounds : ScanBounds}
    {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    {s : StoreRecord} {caller : Frame} {m : Memory} {w : HostWorld} {fuel : Nat} {steps : I32}
    {dynamic : List (Nat × List X86.Byte)}
    (inputs : ReaderInputs env bounds st out cost s caller m w fuel steps dynamic)
    (memory : EvalMemory st.eval m)
    (source : ReadCost browserReaderContext (readRawState st) out value events cost) :
    ReaderSourceResult (readRawState st) out value := by
  exact read_cost_source_invariant browserReaderContext source
    (inputs.representation.sourceInvariant memory).raw
    (Nat.le_trans inputs.atomSpace inputs.limits.atomLimit) inputs.cellEncoding

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.InternNamesStored.offsetsEncoded
#print axioms SectorLisp.WasmBridge.RepairedReader.InternDynamicStored.offsetsEncoded
#print axioms SectorLisp.WasmBridge.RepairedReader.ReaderMemory.sourceInvariant
#print axioms SectorLisp.WasmBridge.RepairedReader.ReaderInputs.cellEncoding
#print axioms SectorLisp.WasmBridge.RepairedReader.ReaderSourceInvariant.raw
#print axioms SectorLisp.WasmBridge.RepairedReader.ReaderInputs.resetSourceResult
