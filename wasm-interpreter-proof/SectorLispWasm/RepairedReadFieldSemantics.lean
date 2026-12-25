import SectorLisp.AssemblyReadFields
import SectorLispWasm.RepairedReadAtomicView

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- The shared original-source byte function is the already proved physical
record view. This is definitional agreement of source functions, not a run premise. -/
theorem source_record_byte (records : List (Nat × List X86.Byte)) (address : Nat) :
    AssemblyReader.recordByte records address=recordByte records address := by
  induction records with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨offset,name⟩
    simp only [AssemblyReader.recordByte,recordByte,ih]

theorem source_record_fields (records : List (Nat × List X86.Byte)) :
    AssemblyReader.recordAtomicFields records=viewAtomicFields (recordByte records) := by
  funext symbol
  simp only [AssemblyReader.recordAtomicFields,AssemblyReader.recordHalf,
    source_record_byte,viewAtomicFields,sourceHalf,halfWord]
  rfl

/-- Existing complete reader-memory representation proves the shared source
refresh from the actual final RAM. No frozen-map equality is assumed. -/
theorem ReaderMemory.refreshed_eval_memory {env : ReadRuntime}
    {st : AssemblyReader.ReaderState} {dynamic : List (Nat × List X86.Byte)} {m : Memory}
    (memory : ReaderMemory env st dynamic m)
    (heap : AssocMemory st.eval.data.heap st.eval.data.next m) :
    EvalMemory (AssemblyReader.refreshFields st).eval m := by
  simpa only [AssemblyReader.refreshFields,source_record_fields] using
    memory.eval_memory_from_records heap

/-- The old evaluator predicate requiring every defined atomic field to lie
before the name frontier cannot be retained after the physical source fix.
The initialized zero suffix has real fields too. This is an invariant/domain
obligation, not a counterexample to Lean or a claimed interpreter runtime bug. -/
theorem ReaderMemory.refreshed_domain_not_protected {env : ReadRuntime}
    {st : AssemblyReader.ReaderState} {dynamic : List (Nat × List X86.Byte)} {m : Memory}
    (memory : ReaderMemory env st dynamic m) (room : st.finish+3<32768) :
    ¬(∀ symbol p q, (AssemblyReader.refreshFields st).eval.atomicFields symbol=some (p,q) →
      symbol+3<st.finish) := by
  have zero : ∀ address, st.finish≤address → recordByte st.records address=0 := by
    rw [memory.records]
    exact memory.memory.dynamicNames.byte_above
  have field : viewAtomicFields (recordByte st.records) st.finish=
      some (.atom 0,.atom 0) := by
    simp only [viewAtomicFields,sourceHalf,halfWord,zero st.finish (by omega),
      zero (st.finish+1) (by omega),zero (st.finish+2) (by omega),
      zero (st.finish+2+1) (by omega)]
    simp [room]
  have sourceField : (AssemblyReader.refreshFields st).eval.atomicFields st.finish=
      some (.atom 0,.atom 0) := by
    simpa only [AssemblyReader.refreshFields,source_record_fields] using field
  intro protectedDomain
  have bad:=protectedDomain st.finish (.atom 0) (.atom 0) sourceField
  omega

/-- Every finite corrected source READ supplies its own original cost annotation
and the same complete native31 run, with the refreshed source field memory.
The inputs retain the existing initial representation and finite host/resources;
no primitive cost annotation or successful future machine state is supplied. -/
theorem read_fields_evaluator_correct (env : EvaluatorRuntime)
    (bounds : ScanBounds)
    {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyReader.ReadFields browserReaderContext (readRawState st) out value events) :
    ∃ cost, ∀ (b : HostBindings) (s : StoreRecord) (caller : Frame) (m : Memory)
      (w : HostWorld) (fuel : Nat) (steps hits : I32) (dynamic : List (Nat × List X86.Byte)),
      EvaluatorState env st.eval.data.next fuel st.finish steps
        (BitVec.ofNat 32 st.eval.cache.toNat) (extendedByte st.pending)
        (BitVec.ofNat 32 bounds.scratch) hits s m →
      EvalMemory st.eval m →
      ReaderInputs env.toReadRuntime bounds st out cost s caller m w fuel steps dynamic →
      ∃ actions s' m' w' dynamic' consumed,
        BrowserRun b actions ⟨s,caller,[.basic (.call 31)],w⟩
          ⟨s',caller,[const32 (runtimeWord value)],w'⟩ ∧
        EvaluatorState env out.eval.data.next (fuel-cost) out.finish
          (steps+BitVec.ofNat 32 cost) (BitVec.ofNat 32 out.eval.cache.toNat)
          (extendedByte out.pending) (BitVec.ofNat 32 bounds.scratch) hits s' m' ∧
        EvalMemory out.eval m' ∧ Encodable value ∧
        ReaderMemory env.toReadRuntime out dynamic' m' ∧ ScanMemory bounds m' ∧
        lengthMem m≤lengthMem m' ∧
        ReadSourceEffects browserReaderContext (readRawState st) out events consumed ∧
        ScanEffects w w' ((readRawState st).eval.world.keys.take consumed) ∧
        ScanInput w' out.eval.world.keys ∧ ReaderStoreFrame s s' ∧
        ScanPreserves m m' st.finish := by
  obtain ⟨parsed,read,rfl⟩:=source
  obtain ⟨cost,costed⟩:=read_cost_exists browserReaderContext read
  refine ⟨cost,?_⟩
  intro b s caller m w fuel steps hits dynamic state memory inputs
  have rawInputs : ReaderInputs env.toReadRuntime bounds st parsed cost
      s caller m w fuel steps dynamic :=
    ⟨inputs.state,inputs.representation,inputs.scanMemory,inputs.limits,
      inputs.heapSpace,inputs.atomSpace,inputs.queueBound,inputs.enough,
      inputs.instanceEq,inputs.input,inputs.valid,inputs.noMutations,
      inputs.outputRoom,inputs.eventRoom⟩
  obtain ⟨actions,s',m',w',dynamic',consumed,run,result,heap,encoded,atomic,
    names,pages,growth,sourceEffects,effects,input',frame,bytesFrame⟩ :=
    evaluator_read_heap_correct env bounds b costed s caller m w fuel steps hits
      dynamic state memory rawInputs
  have refreshedNames : ReaderMemory env.toReadRuntime
      (AssemblyReader.refreshFields parsed) dynamic' m' := ⟨names.records,names.memory⟩
  have refreshedEffects : ReadSourceEffects browserReaderContext (readRawState st)
      (AssemblyReader.refreshFields parsed) events consumed :=
    ⟨sourceEffects.bound,sourceEffects.keys,sourceEffects.events,sourceEffects.teletype,
      sourceEffects.heap,sourceEffects.frontier⟩
  exact ⟨actions,s',m',w',dynamic',consumed,run,result,names.refreshed_eval_memory heap,
    encoded,refreshedNames,pages,growth,refreshedEffects,effects,input',frame,bytesFrame⟩

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.source_record_byte
#print axioms SectorLisp.WasmBridge.RepairedReader.source_record_fields
#print axioms SectorLisp.WasmBridge.RepairedReader.ReaderMemory.refreshed_eval_memory
#print axioms SectorLisp.WasmBridge.RepairedReader.ReaderMemory.refreshed_domain_not_protected
#print axioms SectorLisp.WasmBridge.RepairedReader.read_fields_evaluator_correct
