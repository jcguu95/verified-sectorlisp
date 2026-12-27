import SectorLispWasm.RepairedRawFieldView
import SectorLispWasm.RepairedEvaluatorAllocation
import SectorLispWasm.RepairedCollectorEvaluatorState
import SectorLispWasm.SourceNames

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- The existing repaired runtime and exact current name/heap memory, with
    decoder-admitted fields instead of an atom-only field-map equation. This
    changes a proof invariant, not the interpreter or its machine semantics. -/
structure RawRecordEvaluationState (env : EvaluatorRuntime) (bounds : ScanBounds)
    (st : AssemblyLisp.EvalState) (names : SourceNames) (fuel : Nat)
    (steps pending hits : I32) (s : StoreRecord) (m : Memory)
    (dynamic : List (Nat × List X86.Byte)) : Prop where
  runtime : EvaluatorState env st.data.next fuel names.finish steps
    (BitVec.ofNat 32 st.cache.toNat) pending (BitVec.ofNat 32 bounds.scratch) hits s m
  memory : EvalMemory st m
  nameMemory : ReadMemory env.toReadRuntime st.data.heap st.data.next names.finish dynamic m
  pages : ScanMemory bounds m
  records : names.records = InitialBuiltins.originalRecords ++ dynamic
  fields : st.atomicFields = rawFields (recordByte names.records)

/-- The full raw state supplies actual CAR10/CDR11 for every source fetch.
    Fetching a cell-valued field does not silently assume that it is allocated. -/
theorem RawRecordEvaluationState.native_fields {env : EvaluatorRuntime} {bounds : ScanBounds}
    {st : AssemblyLisp.EvalState} {names : SourceNames} {fuel : Nat}
    {steps pending hits : I32} {s : StoreRecord} {m : Memory}
    {dynamic : List (Nat × List X86.Byte)}
    (state : RawRecordEvaluationState env bounds st names fuel steps pending hits s m dynamic)
    (caller : Frame) (instanceEq : caller.inst = env.inst) {pointer p q : Ptr}
    (found : AssemblyLisp.fetch st pointer = some (p,q)) :
    ReduceTrans (s,caller,[const32 (runtimeWord pointer),.basic (.call 10)])
      (s,caller,[const32 (runtimeWord p)]) ∧
    ReduceTrans (s,caller,[const32 (runtimeWord pointer),.basic (.call 11)])
      (s,caller,[const32 (runtimeWord q)]) :=
  state.memory.fields state.runtime.toReadRuntimeState caller instanceEq found

/-- Exact raw-record coherence derives the existing field-width invariant.
    Neither a heap bound of 8192 nor cell liveness is a premise. -/
theorem RawRecordEvaluationState.field_widths {env : EvaluatorRuntime} {bounds : ScanBounds}
    {st : AssemblyLisp.EvalState} {names : SourceNames} {fuel : Nat}
    {steps pending hits : I32} {s : StoreRecord} {m : Memory}
    {dynamic : List (Nat × List X86.Byte)}
    (state : RawRecordEvaluationState env bounds st names fuel steps pending hits s m dynamic) :
    SourceHeap.AtomicFieldWidths st := by
  intro symbol p q found
  rw [state.fields] at found
  exact raw_fields_widths (recordByte names.records) st symbol p q found

/-- Original finite READ constructs its cost and actual native31 execution,
    returning the full raw-record evaluator state at the same final RAM.
    Initial runtime/memory and successful resource/host duties stay explicit. -/
theorem raw_read_record_state (env : EvaluatorRuntime) (bounds : ScanBounds)
    {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyReader.Read browserReaderContext (readRawState st) out value events) :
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
        RawRecordEvaluationState env bounds
          {out.eval with atomicFields := rawFields (recordByte out.records)}
          (.ofReader out) (fuel-cost) (steps+BitVec.ofNat 32 cost) (extendedByte out.pending) hits
          s' m' dynamic' ∧
        Encodable value ∧ lengthMem m ≤ lengthMem m' ∧
        ReadSourceEffects browserReaderContext (readRawState st) out events consumed ∧
        ScanEffects w w' ((readRawState st).eval.world.keys.take consumed) ∧
        ScanInput w' out.eval.world.keys ∧ ReaderStoreFrame s s' ∧
        ScanPreserves m m' st.finish := by
  obtain ⟨cost,correct⟩ := raw_read_evaluator_correct env bounds source
  refine ⟨cost,?_⟩
  intro b s caller m w fuel steps hits dynamic initial memory inputs
  obtain ⟨actions,s',m',w',dynamic',consumed,run,runtime,fields,encoded,names,
    pages,growth,sourceEffects,effects,input',frame,bytes⟩ :=
    correct b s caller m w fuel steps hits dynamic initial memory inputs
  exact ⟨actions,s',m',w',dynamic',consumed,run,
    ⟨runtime,fields,names.memory,pages,names.records,rfl⟩,
    encoded,growth,sourceEffects,effects,input',frame,bytes⟩

/-- The actual alloc12 call retains all raw fields, ordered records and common
    state. Allocation capacities are entry duties; no successor state or run
    is supplied as a premise. Encodable arguments need not be live cells. -/
theorem RawRecordEvaluationState.alloc_correct {env : EvaluatorRuntime} {bounds : ScanBounds}
    {st : AssemblyLisp.EvalState} {names : SourceNames} {fuel : Nat}
    {steps pending hits : I32} {s : StoreRecord} {m : Memory}
    {dynamic : List (Nat × List X86.Byte)}
    (state : RawRecordEvaluationState env bounds st names fuel steps pending hits s m dynamic)
    (b : HostBindings) (caller : Frame) (world : HostWorld) (p q : Ptr)
    (positive : 0 < fuel) (room : st.data.next < env.heapLimit)
    (layout : cellAddress env.heapLimit ≤ bounds.scratch) (instanceEq : caller.inst = env.inst)
    (hp : Encodable p) (hq : Encodable q) :
    let h := state.runtime.toReadRuntimeState.allocContext state.pages positive room layout
    ∃ actions, BrowserRun b actions
      ⟨s,caller,[const32 (runtimeWord p),const32 (runtimeWord q),.basic (.call 12)],world⟩
      ⟨fullAllocStore s m st.data.next h p q,caller,[const32 (runtimeWord (.cell st.data.next))],world⟩ ∧
    RawRecordEvaluationState env bounds (AssemblyLisp.alloc st p q) names (fuel-1) (steps+1)
      pending hits (fullAllocStore s m st.data.next h p q)
      (cellMemory (ensuredMemory m (allocEnd st.data.next)) st.data.next p q) dynamic ∧
    lengthMem m ≤ lengthMem (cellMemory (ensuredMemory m (allocEnd st.data.next)) st.data.next p q) ∧
    Encodable (.cell st.data.next) := by
  obtain ⟨actions,run,runtime,memory,nameMemory,pages,growth,encoded⟩ :=
    evaluator_alloc_correct env bounds b st fuel names.finish steps
      (BitVec.ofNat 32 st.cache.toNat) pending hits s m caller world dynamic p q
      state.runtime state.memory state.nameMemory state.pages positive room layout instanceEq hp hq
  exact ⟨actions,run,⟨runtime,memory,nameMemory,pages,state.records,state.fields⟩,growth,encoded⟩

/-- Actual collector results and frames restore the full raw state. The new
    heap's child encodings remain explicit; this is not all18 simulation or a
    proof that an arbitrary dangling decoded pointer can be collected. -/
theorem RawRecordEvaluationState.afterCollector {env : EvaluatorRuntime} {bounds : ScanBounds}
    (profile : EvaluatorCopyProfile env) (maximum : profile.runtime.maxPages = bounds.maxPages)
    {st : AssemblyLisp.EvalState} {names : SourceNames} {fuel used next : Nat} {heap : Heap}
    {steps pending hits : I32} {s s' : StoreRecord} {m m' : Memory}
    {dynamic : List (Nat × List X86.Byte)}
    (initial : RawRecordEvaluationState env bounds st names fuel steps pending hits s m dynamic)
    (post : CollectedState profile.runtime heap next (fuel-used) (steps+BitVec.ofNat 32 used) s' m')
    (children : ∀ index p q, heap index = some (p,q) → Encodable p ∧ Encodable q)
    (globals : PairlisStoreFrame s s') (growth : lengthMem m ≤ lengthMem m')
    (bytes : ScanPreserves m m' 65536) :
    RawRecordEvaluationState env bounds (AssemblyLisp.collect st heap next) names
      (fuel-used) (steps+BitVec.ofNat 32 used) pending hits s' m' dynamic := by
  refine ⟨initial.runtime.afterCollector profile post globals,
    initial.memory.afterCollector (post.toAssocMemory children) rfl bytes growth,?_,
    ScanMemory.afterCollector post maximum,initial.records,initial.fields⟩
  exact initial.nameMemory.afterCollector bytes growth post.stored post.covers
    (by have bound := initial.runtime.finishBound; omega)

end SectorLisp.WasmBridge.RepairedReader

#print axioms SectorLisp.WasmBridge.RepairedReader.RawRecordEvaluationState.native_fields
#print axioms SectorLisp.WasmBridge.RepairedReader.RawRecordEvaluationState.field_widths
#print axioms SectorLisp.WasmBridge.RepairedReader.raw_read_record_state
#print axioms SectorLisp.WasmBridge.RepairedReader.RawRecordEvaluationState.alloc_correct
#print axioms SectorLisp.WasmBridge.RepairedReader.RawRecordEvaluationState.afterCollector
