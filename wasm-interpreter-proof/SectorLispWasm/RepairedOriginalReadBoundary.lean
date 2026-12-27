import SectorLispWasm.RepairedPartialFieldGcContinuation
import SectorLispWasm.RepairedInitializedEvaluator

namespace SectorLisp.WasmBridge.RepairedReader.OriginalReadBoundary
open Wasm SlispCompiler.Wasm

/-- The same actual original native31 return, retaining every state, name,
    frozen-field, byte-frame and ordered host observation, now supplies the
    defined-field inclusion and atom-only duties for recursive source lifting. -/
def Result (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (st out : AssemblyReader.ReaderState) (value : Ptr) (events : List X86.BiosEvent) (cost : Nat)
    (s : StoreRecord) (caller : Frame) (m : Memory) (w : HostWorld) (fuel : Nat) (steps hits : I32) : Prop :=
    ∃ actions s' m' w' dynamic' consumed,
      BrowserRun b actions ⟨s,caller,[.basic (.call 31)],w⟩
        ⟨s',caller,[const32 (runtimeWord value)],w'⟩ ∧
      EvaluatorState env out.eval.data.next (fuel-cost) out.finish (steps+BitVec.ofNat 32 cost)
        (BitVec.ofNat 32 out.eval.cache.toNat) (extendedByte out.pending) (BitVec.ofNat 32 bounds.scratch) hits s' m' ∧
      EvalMemory out.eval m' ∧ Encodable value ∧ ReaderAtomicBelow out ∧
      out.eval.atomicFields=st.eval.atomicFields ∧
      ReaderMemory env.toReadRuntime out dynamic' m' ∧ ScanMemory bounds m' ∧ lengthMem m≤lengthMem m' ∧
      ReadSourceEffects browserReaderContext (readRawState st) out events consumed ∧
      ScanEffects w w' ((readRawState st).eval.world.keys.take consumed) ∧ ScanInput w' out.eval.world.keys ∧
      ReaderStoreFrame s s' ∧ ScanPreserves m m' st.finish ∧
      PartialFieldLift.Included out.eval (SourceNames.ofReader out) ∧ RawGcBoundary.AtomFields out.eval

/-- All original finite READ children construct actual native31; the two
    new field duties are derived from its same final memory and frozen map.
    Ordinary entry memory, protected domain, finite resources and atom-only
    initial fields remain explicit. No future execution is a premise. -/
theorem read_correct (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    (source : ReadCost browserReaderContext (readRawState st) out value events cost)
    (s : StoreRecord) (caller : Frame) (m : Memory) (w : HostWorld) (fuel : Nat) (steps hits : I32)
    (dynamic : List (Nat × List X86.Byte))
    (state : EvaluatorState env st.eval.data.next fuel st.finish steps
      (BitVec.ofNat 32 st.eval.cache.toNat) (extendedByte st.pending) (BitVec.ofNat 32 bounds.scratch) hits s m)
    (memory : EvalMemory st.eval m) (below : ReaderAtomicBelow st)
    (atoms : RawGcBoundary.AtomFields st.eval)
    (inputs : ReaderInputs env.toReadRuntime bounds st out cost s caller m w fuel steps dynamic) :
    Result env bounds b st out value events cost s caller m w fuel steps hits := by
  obtain ⟨actions,s',m',w',dynamic',consumed,run,state',memory',encoded,below',atomic,names,pages,
    growth,sourceEffects,effects,input',globals,bytes⟩:=
    evaluator_read_memory_correct env bounds b source s caller m w fuel steps hits dynamic state memory below inputs
  have included:=PartialFieldLift.ReaderMemory.included names memory'
  have atoms' : RawGcBoundary.AtomFields out.eval := by
    intro symbol p q found
    rw [atomic] at found
    exact atoms symbol p q found
  exact ⟨actions,s',m',w',dynamic',consumed,run,state',memory',encoded,below',atomic,names,pages,
    growth,sourceEffects,effects,input',globals,bytes,included,atoms'⟩

/-- Actual native31 from the original initialized frozen reader, for every
    finite source derivation and every admitted browser option. Initialization
    derives all entry memory/closure/field duties; ordinary scalar source-size,
    fuel and host capacities remain explicit. No source map is refreshed. -/
theorem initialized_read (options : BrowserWarmup.Options) (maxToken : Nat) (fits : maxToken<32768)
    (world : X86.BiosWorld) {out : AssemblyReader.ReaderState} {value : Ptr}
    {events : List X86.BiosEvent} {cost : Nat}
    (source : ReadCost browserReaderContext (readRawState (InitialSource.reader world)) out value events cost)
    (ceiling : EvaluationCeiling) (b : HostBindings) (caller : Frame) (host : HostWorld)
    (heapBound : out.eval.data.next≤ceiling.heap) (heapSpace : ceiling.heap≤options.heapLimit)
    (atomBound : out.finish≤ceiling.atoms) (initialAtomBound : 478≤ceiling.atoms)
    (atomSpace : ceiling.atoms≤options.atomLimit) (queue : world.keys.length≤maxToken)
    (fuel : world.keys.length+cost≤options.fuel) (inst : caller.inst=RepairedInitialization.inst)
    (input : ScanInput host world.keys) (valid : ∀ key∈world.keys,key.scan=0 ∧ key.ascii.toNat≤127)
    (mutations : host.mutations=[])
    (output : host.output.length+(events.filterMap biosOutput).length+
      (world.keys.flatMap (AssemblyReader.keyRequests browserReaderContext)).length≤262144)
    (eventRoom : host.events.length+events.length+
      (world.keys.flatMap (AssemblyReader.keyEvents browserReaderContext)).length≤524288) :
    Result (Profiles.evaluator options).toEvaluatorRuntime (InitializedEvaluator.bounds options maxToken fits) b
      (InitialSource.reader world) out value events cost (BrowserWarmup.restored options) caller
      InitialData.memory host options.fuel 0 0 := by
  have inputs:=InitializedEvaluator.inputs options maxToken fits world events cost ceiling caller host
    heapSpace initialAtomBound atomSpace queue fuel inst input valid mutations output eventRoom
  have readerInputs : ReaderInputs (Profiles.evaluator options).toEvaluatorRuntime.toReadRuntime
      (InitializedEvaluator.bounds options maxToken fits) (InitialSource.reader world) out cost
      (BrowserWarmup.restored options) caller InitialData.memory host options.fuel 0 [] := by
    refine ⟨inputs.state.runtime.toReadRuntimeState,⟨?_,inputs.state.names⟩,inputs.state.pages,inputs.limits,
      Nat.le_trans heapBound inputs.heapSpace,Nat.le_trans atomBound inputs.atomSpace,inputs.queueBound,
      inputs.enough,inputs.instanceEq,inputs.input,inputs.valid,inputs.noMutations,?_,?_⟩
    · simp only [InitialSource.reader,List.append_nil]
    · have room:=inputs.outputRoom
      change host.output.length+(world.keys.flatMap (AssemblyReader.keyRequests browserReaderContext)).length≤262144
      omega
    · have room:=inputs.eventRoom
      change host.events.length+(world.keys.flatMap (AssemblyReader.keyEvents browserReaderContext)).length≤524288
      omega
  exact read_correct _ _ b source _ caller _ host options.fuel 0 0 [] inputs.state.runtime
    (InitialSource.eval_memory world) (InitialSource.reader_atomic_below world)
    (RawGcBoundary.initial_atom_fields world) readerInputs

/-- The actual initialized original READ supplies both duties for all18
    record-named Eval branches. The exact raw source child and final inclusion/
    atom-only fields are derived; every original PRINT alias and both mixed
    GC orders remain allowed. This is a source lift after actual READ, not a
    claim of native22 execution or arbitrary original metadata annotation. -/
theorem initialized_read_lift_eval (options : BrowserWarmup.Options) (maxToken : Nat) (fits : maxToken<32768)
    (world : X86.BiosWorld) {out : AssemblyReader.ReaderState} {value : Ptr}
    {events : List X86.BiosEvent} {cost : Nat}
    (source : ReadCost browserReaderContext (readRawState (InitialSource.reader world)) out value events cost)
    (ceiling : EvaluationCeiling) (b : HostBindings) (caller : Frame) (host : HostWorld)
    (heapBound : out.eval.data.next≤ceiling.heap) (heapSpace : ceiling.heap≤options.heapLimit)
    (atomBound : out.finish≤ceiling.atoms) (initialAtomBound : 478≤ceiling.atoms)
    (atomSpace : ceiling.atoms≤options.atomLimit) (queue : world.keys.length≤maxToken)
    (fuel : world.keys.length+cost≤options.fuel) (inst : caller.inst=RepairedInitialization.inst)
    (input : ScanInput host world.keys) (valid : ∀ key∈world.keys,key.scan=0 ∧ key.ascii.toNat≤127)
    (mutations : host.mutations=[])
    (output : host.output.length+(events.filterMap biosOutput).length+
      (world.keys.flatMap (AssemblyReader.keyRequests browserReaderContext)).length≤262144)
    (eventRoom : host.events.length+events.length+
      (world.keys.flatMap (AssemblyReader.keyEvents browserReaderContext)).length≤524288)
    {metadata : PrimitiveSourceMetadata} (stable : FieldLift.StableMetadata metadata)
    {evaluated : AssemblyLisp.EvalState} {environment result : Ptr}
    {evalEvents : List X86.BiosEvent} {evalCost : Nat} {after : SourceNames}
    (eval : RecordNamedEvalCost metadata out.eval value environment evaluated result evalEvents evalCost
      (SourceNames.ofReader out) after) :
    Result (Profiles.evaluator options).toEvaluatorRuntime (InitializedEvaluator.bounds options maxToken fits) b
      (InitialSource.reader world) out value events cost (BrowserWarmup.restored options) caller
      InitialData.memory host options.fuel 0 0 ∧
    PartialFieldLift.Included evaluated after ∧ RawGcBoundary.AtomFields evaluated ∧
    RawRecordNamedEvalCost metadata (FieldLift.state (SourceNames.ofReader out) out.eval) value environment
      (FieldLift.state after evaluated) result evalEvents evalCost (SourceNames.ofReader out) after := by
  have actual:=initialized_read options maxToken fits world source ceiling b caller host heapBound heapSpace
    atomBound initialAtomBound atomSpace queue fuel inst input valid mutations output eventRoom
  have savedActual:=actual
  obtain ⟨actions,s',m',w',dynamic',consumed,run,state',memory',encoded,below',atomic,names,pages,
    growth,sourceEffects,effects,input',globals,bytes,included,atoms⟩:=actual
  obtain ⟨included',lifted⟩:=PartialFieldLift.eval stable eval included
  exact ⟨savedActual,included',RawGcBoundary.eval_atoms eval atoms,lifted⟩

/-- Both actual warmup36 and original native31 READ are constructed for
    every admitted browser setting and finite source derivation. Exact host
    fuel/steps restoration and rule reset separate the two calls; original
    frozen fields, full state and ordered observations are retained. -/
theorem initialized_warmup_read (options : BrowserWarmup.Options) (maxToken : Nat) (fits : maxToken<32768)
    (world : X86.BiosWorld) {out : AssemblyReader.ReaderState} {value : Ptr}
    {events : List X86.BiosEvent} {cost : Nat}
    (source : ReadCost browserReaderContext (readRawState (InitialSource.reader world)) out value events cost)
    (ceiling : EvaluationCeiling) (b : HostBindings) (caller : Frame) (host : HostWorld)
    (heapBound : out.eval.data.next≤ceiling.heap) (heapSpace : ceiling.heap≤options.heapLimit)
    (atomBound : out.finish≤ceiling.atoms) (initialAtomBound : 478≤ceiling.atoms)
    (atomSpace : ceiling.atoms≤options.atomLimit) (queue : world.keys.length≤maxToken)
    (fuel : world.keys.length+cost≤options.fuel) (inst : caller.inst=RepairedInitialization.inst)
    (input : ScanInput host world.keys) (valid : ∀ key∈world.keys,key.scan=0 ∧ key.ascii.toNat≤127)
    (mutations : host.mutations=[])
    (output : host.output.length+(events.filterMap biosOutput).length+
      (world.keys.flatMap (AssemblyReader.keyRequests browserReaderContext)).length≤262144)
    (eventRoom : host.events.length+events.length+
      (world.keys.flatMap (AssemblyReader.keyEvents browserReaderContext)).length≤524288) :
    ∃ warmupActions,
      BrowserRun b warmupActions
        ⟨BrowserWarmup.prepared options,caller,[.basic (.call 36)],host⟩
        ⟨BrowserWarmup.warmed options,caller,[const32 0],hitWorld host 0⟩ ∧
      BrowserWarmup.restored options=
        writeGlobal (writeGlobal (BrowserWarmup.warmed options) 3 ⟨.mut,.int32 0⟩
          (.int32 (BitVec.ofNat 32 options.fuel))) 4 ⟨.mut,.int32 1⟩ (.int32 0) ∧
      BrowserWarmup.restoreWorld (hitWorld host 0)=BrowserWarmup.restoreWorld host ∧
      Result (Profiles.evaluator options).toEvaluatorRuntime (InitializedEvaluator.bounds options maxToken fits) b
        (InitialSource.reader world) out value events cost (BrowserWarmup.restored options) caller
        InitialData.memory (BrowserWarmup.restoreWorld host) options.fuel 0 0 := by
  obtain ⟨actions,warmup,state⟩:=BrowserWarmup.native_run options b host caller inst
  have read:=initialized_read options maxToken fits world source ceiling b caller (BrowserWarmup.restoreWorld host)
    heapBound heapSpace atomBound initialAtomBound atomSpace queue fuel inst input valid mutations output eventRoom
  exact ⟨actions,warmup,rfl,BrowserWarmup.restore_world host,read⟩

/-- Every finite ORIGINAL initialized READ supplies its own source-only
    cost, then both actual warmup36 and native31 under ordinary capacity/fuel/
    host duties. No named-cost certificate, refreshed source map, selected
    expression, successful future run or post-state representation is assumed. -/
theorem original_warmup_read (options : BrowserWarmup.Options) (maxToken : Nat) (fits : maxToken<32768)
    (world : X86.BiosWorld) {out : AssemblyReader.ReaderState} {value : Ptr}
    {events : List X86.BiosEvent}
    (source : AssemblyReader.Read browserReaderContext (InitialSource.reader world) out value events) :
    ∃ cost, ReadCost browserReaderContext (readRawState (InitialSource.reader world)) out value events cost ∧
    ∀ (ceiling : EvaluationCeiling) (b : HostBindings) (caller : Frame) (host : HostWorld)
    (_ : out.eval.data.next≤ceiling.heap) (_ : ceiling.heap≤options.heapLimit)
    (_ : out.finish≤ceiling.atoms) (_ : 478≤ceiling.atoms)
    (_ : ceiling.atoms≤options.atomLimit) (_ : world.keys.length≤maxToken)
    (_ : world.keys.length+cost≤options.fuel) (_ : caller.inst=RepairedInitialization.inst)
    (_ : ScanInput host world.keys) (_ : ∀ key∈world.keys,key.scan=0 ∧ key.ascii.toNat≤127)
    (_ : host.mutations=[])
    (_ : host.output.length+(events.filterMap biosOutput).length+
      (world.keys.flatMap (AssemblyReader.keyRequests browserReaderContext)).length≤262144)
    (_ : host.events.length+events.length+
      (world.keys.flatMap (AssemblyReader.keyEvents browserReaderContext)).length≤524288),
    ∃ warmupActions,
      BrowserRun b warmupActions
        ⟨BrowserWarmup.prepared options,caller,[.basic (.call 36)],host⟩
        ⟨BrowserWarmup.warmed options,caller,[const32 0],hitWorld host 0⟩ ∧
      BrowserWarmup.restored options=
        writeGlobal (writeGlobal (BrowserWarmup.warmed options) 3 ⟨.mut,.int32 0⟩
          (.int32 (BitVec.ofNat 32 options.fuel))) 4 ⟨.mut,.int32 1⟩ (.int32 0) ∧
      BrowserWarmup.restoreWorld (hitWorld host 0)=BrowserWarmup.restoreWorld host ∧
      Result (Profiles.evaluator options).toEvaluatorRuntime (InitializedEvaluator.bounds options maxToken fits) b
        (InitialSource.reader world) out value events cost (BrowserWarmup.restored options) caller
        InitialData.memory (BrowserWarmup.restoreWorld host) options.fuel 0 0 := by
  obtain ⟨cost,costed⟩:=read_cost_exists browserReaderContext source
  refine ⟨cost,costed,?_⟩
  intro ceiling b caller host heapBound heapSpace atomBound initialAtomBound atomSpace queue fuel inst
    input valid mutations output eventRoom
  exact initialized_warmup_read options maxToken fits world costed ceiling b caller host heapBound heapSpace
    atomBound initialAtomBound atomSpace queue fuel inst input valid mutations output eventRoom

end SectorLisp.WasmBridge.RepairedReader.OriginalReadBoundary
#print axioms SectorLisp.WasmBridge.RepairedReader.OriginalReadBoundary.read_correct
#print axioms SectorLisp.WasmBridge.RepairedReader.OriginalReadBoundary.initialized_read

#print axioms SectorLisp.WasmBridge.RepairedReader.OriginalReadBoundary.initialized_read_lift_eval

#print axioms SectorLisp.WasmBridge.RepairedReader.OriginalReadBoundary.initialized_warmup_read

#print axioms SectorLisp.WasmBridge.RepairedReader.OriginalReadBoundary.original_warmup_read
