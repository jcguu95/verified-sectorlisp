import SectorLispWasm.RepairedReadFieldSemantics
import SectorLispWasm.SourceNames

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- The same actual evaluator runtime, memory, pages and source name boundary,
with the corrected source-field coherence invariant. The false old requirement
that all fields precede the name frontier is replaced by exact record agreement.
This is a proof invariant, not a different WASM machine or interpreter. -/
structure RecordEvaluationState (env : EvaluatorRuntime) (bounds : ScanBounds)
    (st : AssemblyLisp.EvalState) (names : SourceNames) (fuel : Nat)
    (steps pending hits : I32) (s : StoreRecord) (m : Memory)
    (dynamic : List (Nat × List X86.Byte)) : Prop where
  runtime : EvaluatorState env st.data.next fuel names.finish steps
    (BitVec.ofNat 32 st.cache.toNat) pending (BitVec.ofNat 32 bounds.scratch) hits s m
  memory : EvalMemory st m
  nameMemory : ReadMemory env.toReadRuntime st.data.heap st.data.next names.finish dynamic m
  pages : ScanMemory bounds m
  records : names.records=InitialBuiltins.originalRecords++dynamic
  fields : st.atomicFields=AssemblyReader.recordAtomicFields names.records

/-- Every defined source fetch gives both actual native car10/cdr11 executions
under the same full runtime. No field-call execution is assumed. -/
theorem RecordEvaluationState.native_fields {env : EvaluatorRuntime} {bounds : ScanBounds}
    {st : AssemblyLisp.EvalState} {names : SourceNames} {fuel : Nat}
    {steps pending hits : I32} {s : StoreRecord} {m : Memory}
    {dynamic : List (Nat × List X86.Byte)}
    (state : RecordEvaluationState env bounds st names fuel steps pending hits s m dynamic)
    (f : Frame) (instanceEq : f.inst=env.inst) {ptr p q : Ptr}
    (found : AssemblyLisp.fetch st ptr=some (p,q)) :
    ReduceTrans (s,f,[const32 (runtimeWord ptr),.basic (.call 10)])
      (s,f,[const32 (runtimeWord p)]) ∧
    ReduceTrans (s,f,[const32 (runtimeWord ptr),.basic (.call 11)])
      (s,f,[const32 (runtimeWord q)]) :=
  state.memory.fields state.runtime.toReadRuntimeState f instanceEq found

/-- Corrected finite source READ establishes the complete record-coherent
evaluator state through the same native31 run. Source cost is derived; existing
initial representation and finite runtime/host duties stay explicit. -/
theorem read_fields_record_state (env : EvaluatorRuntime) (bounds : ScanBounds)
    {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyReader.ReadFields browserReaderContext (readRawState st) out value events) :
    ∃ cost, ∀ (b : HostBindings) (s : StoreRecord) (caller : Frame) (m : Memory)
      (w : HostWorld) (fuel : Nat) (steps hits : I32) (dynamic : List (Nat × List X86.Byte)),
      EvaluatorState env st.eval.data.next fuel st.finish steps
        (BitVec.ofNat 32 st.eval.cache.toNat) (extendedByte st.pending)
        (BitVec.ofNat 32 bounds.scratch) hits s m → EvalMemory st.eval m →
      ReaderInputs env.toReadRuntime bounds st out cost s caller m w fuel steps dynamic →
      ∃ actions s' m' w' dynamic' consumed,
        BrowserRun b actions ⟨s,caller,[.basic (.call 31)],w⟩
          ⟨s',caller,[const32 (runtimeWord value)],w'⟩ ∧
        RecordEvaluationState env bounds out.eval (SourceNames.ofReader out)
          (fuel-cost) (steps+BitVec.ofNat 32 cost) (extendedByte out.pending) hits
          s' m' dynamic' ∧ Encodable value ∧ lengthMem m≤lengthMem m' ∧
        ReadSourceEffects browserReaderContext (readRawState st) out events consumed ∧
        ScanEffects w w' ((readRawState st).eval.world.keys.take consumed) ∧
        ScanInput w' out.eval.world.keys ∧ ReaderStoreFrame s s' ∧
        ScanPreserves m m' st.finish := by
  obtain ⟨cost,correct⟩:=read_fields_evaluator_correct env bounds source
  refine ⟨cost,?_⟩
  intro b s caller m w fuel steps hits dynamic initial memory inputs
  obtain ⟨actions,s',m',w',dynamic',consumed,run,runtime,fields,encoded,names,
    pages,growth,sourceEffects,effects,input',frame,bytes⟩:=
    correct b s caller m w fuel steps hits dynamic initial memory inputs
  exact ⟨actions,s',m',w',dynamic',consumed,run,
    ⟨runtime,fields,names.memory,pages,names.records,AssemblyReader.read_fields_atomic source⟩,
    encoded,growth,sourceEffects,effects,input',frame,bytes⟩

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.RecordEvaluationState.native_fields
#print axioms SectorLisp.WasmBridge.RepairedReader.read_fields_record_state
