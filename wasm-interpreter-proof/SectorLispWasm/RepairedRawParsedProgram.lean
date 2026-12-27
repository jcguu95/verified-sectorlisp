import SectorLispWasm.RepairedRawCertifiedMutualSimulation
import SectorLispWasm.RepairedRawParsedRead

namespace SectorLisp.WasmBridge.RepairedReader.RawParsedProgram
open Wasm SlispCompiler.Wasm

/-- Two actual exported calls with the exact intervening host boundary.
Parsing observations are retained separately; evaluation begins with cleared effects.
Display rendering is JavaScript, not an invented final native PRINT call. -/
def Execution (options : Options) (maxToken : Nat) (fits : maxToken<32768) (b : HostBindings)
    (world : X86.BiosWorld) (parsed : AssemblyReader.ReaderState) (root : Ptr)
    (readEvents : List X86.BiosEvent) (readCost : Nat) (replacement : Option (List X86.BiosKey))
    (out : AssemblyLisp.EvalState) (after : SourceNames) (result : Ptr) (events : List X86.BiosEvent)
    (evalCost : Nat) (ceiling : EvaluationCeiling) (caller : Frame) : Prop :=
  ∃ actions s m w pending hits dynamic,
    BrowserRun b actions ⟨BrowserWarmup.restored options,caller,[.basic (.call 31)],initialHost world⟩
      ⟨s,caller,[const32 (runtimeWord root)],w⟩ ∧
    RawRecordEvaluationState (Profiles.evaluator options).toEvaluatorRuntime
      (InitializedEvaluator.bounds options maxToken fits) parsed.eval (.ofReader parsed)
      (options.fuel-readCost) (BitVec.ofNat 32 readCost) pending hits s m dynamic ∧
    EvaluationEffects (initialHost world) w readEvents ∧
    Encodable root ∧ lengthMem InitialData.memory≤lengthMem m ∧ ScanInput w parsed.eval.world.keys ∧
    RawRecordEvaluationResult (Profiles.evaluator options).toEvaluatorRuntime
      (InitializedEvaluator.bounds options maxToken fits) b out after result events evalCost ceiling
      (evaluationCall 22 root (.atom 0) caller) (options.fuel-readCost) (BitVec.ofNat 32 readCost)
      (ParseBoundary.store (Profiles.evaluator options).toEvaluatorRuntime s
        (BitVec.ofNat 32 parsed.eval.cache.toNat) pending) caller m (ParseBoundary.host w replacement)

/-- Full parsed program correctness for the explicit SOURCE-certified evaluator.
The root and all Eval memory come from actual initialized outer READ. Concrete
profiles and both calls are constructed, with no future machine/run premise.
Certificate existence for the entire original specification remains open. -/
theorem certified_program (options : Options) (maxToken : Nat) (fits : maxToken<32768)
    (world : X86.BiosWorld) {parsed : AssemblyReader.ReaderState} {root : Ptr}
    {readEvents : List X86.BiosEvent} {readCost : Nat}
    (readSource : ReadRawFieldsCost browserReaderContext (readRawState (refreshRawFields (InitialSource.reader world))) parsed root readEvents readCost)
    (replacement : Option (List X86.BiosKey)) (metadata : PrimitiveSourceMetadata)
    (ceiling : EvaluationCeiling) {out : AssemblyLisp.EvalState} {after : SourceNames}
    {result : Ptr} {events : List X86.BiosEvent} {evalCost : Nat}
    (evalSource : RawRecordCertifiedEvalCost metadata ceiling (ParseBoundary.source parsed.eval replacement)
      root (.atom 0) out result events evalCost (.ofReader parsed) after)
    (conditions : Conditions options maxToken world parsed readCost replacement events evalCost ceiling)
    (b : HostBindings) (caller : Frame) (instanceEq : caller.inst=RepairedInitialization.inst) :
    ReadRawFields browserReaderContext (readRawState (refreshRawFields (InitialSource.reader world))) parsed root readEvents ∧
    AssemblyLisp.Eval (rawPrimitiveEffects metadata) (ParseBoundary.source parsed.eval replacement)
      root (.atom 0) out result events ∧
    Execution options maxToken fits b world parsed root readEvents readCost replacement
      out after result events evalCost ceiling caller := by
  obtain ⟨actions,s,m,w,pending,hits,dynamic,run,named,heap,atoms,encoded,growth,effects,input⟩ :=
    initialized_read_record options maxToken fits world readSource replacement events evalCost ceiling conditions b caller instanceEq
  have named' : RawRecordEvaluationState (Profiles.evaluator options).toEvaluatorRuntime
      (InitializedEvaluator.bounds options maxToken fits) parsed.eval (.ofReader parsed)
      (options.fuel-readCost) (BitVec.ofNat 32 readCost) pending hits s m dynamic := by
    simpa only [BitVec.ofNat_eq_ofNat,BitVec.zero_add] using named
  have inputs := evaluation_inputs options maxToken fits world parsed readCost replacement events evalCost
    ceiling conditions s m w pending hits dynamic caller named' input effects.mutations instanceEq
  have evaluation := raw_record_certified_eval_simulation (Profiles.evaluator options)
    (InitializedEvaluator.bounds options maxToken fits) b metadata ceiling
    (Profiles.copyProfile options) rfl 16 (Profiles.collector_binding options).1
    (Profiles.collector_binding options).2 (Profiles.printer options) (Profiles.printer_bindings options)
    evalSource (options.fuel-readCost) (BitVec.ofNat 32 readCost) 0 hits
    (ParseBoundary.store (Profiles.evaluator options).toEvaluatorRuntime s
      (BitVec.ofNat 32 parsed.eval.cache.toNat) pending) m caller (ParseBoundary.host w replacement)
    dynamic inputs
  exact ⟨read_raw_fields_cost_erases readSource,raw_record_certified_eval_original evalSource,
    actions,s,m,w,pending,hits,dynamic,run,named',effects,encoded,growth,input,evaluation⟩

/-- Corrected finite READ always supplies its annotation. The still explicit
certificate duty applies to subsequent Eval, not to existence of a READ cost. -/
theorem read_fields_program (options : Options) (maxToken : Nat) (fits : maxToken<32768)
    (world : X86.BiosWorld) {parsed : AssemblyReader.ReaderState} {root : Ptr}
    {readEvents : List X86.BiosEvent}
    (readSource : ReadRawFields browserReaderContext (readRawState (refreshRawFields (InitialSource.reader world))) parsed root readEvents) :
    ∃ readCost, ReadRawFieldsCost browserReaderContext (readRawState (refreshRawFields (InitialSource.reader world))) parsed root readEvents readCost ∧
      ∀ (replacement : Option (List X86.BiosKey)) (metadata : PrimitiveSourceMetadata)
        (ceiling : EvaluationCeiling) (out : AssemblyLisp.EvalState) (after : SourceNames)
        (result : Ptr) (events : List X86.BiosEvent) (evalCost : Nat),
      RawRecordCertifiedEvalCost metadata ceiling (ParseBoundary.source parsed.eval replacement)
        root (.atom 0) out result events evalCost (.ofReader parsed) after →
      Conditions options maxToken world parsed readCost replacement events evalCost ceiling →
      ∀ (b : HostBindings) (caller : Frame), caller.inst=RepairedInitialization.inst →
      AssemblyLisp.Eval (rawPrimitiveEffects metadata) (ParseBoundary.source parsed.eval replacement)
        root (.atom 0) out result events ∧
      Execution options maxToken fits b world parsed root readEvents readCost replacement
        out after result events evalCost ceiling caller := by
  obtain ⟨cost,source⟩:=read_raw_fields_cost_exists readSource
  refine ⟨cost,source,?_⟩
  intro replacement metadata ceiling out after result events evalCost evalSource conditions b caller instanceEq
  exact (certified_program options maxToken fits world source replacement metadata ceiling evalSource conditions b caller instanceEq).2

/-- Exact separated source/evaluation observations and combined fuel/steps.
Parser echo does not leak into the cleared evaluation output buffer. -/
theorem Execution.observations {options : Options} {maxToken : Nat} {fits : maxToken<32768}
    {b : HostBindings} {world : X86.BiosWorld} {parsed : AssemblyReader.ReaderState} {root : Ptr}
    {readEvents : List X86.BiosEvent} {readCost : Nat} {replacement : Option (List X86.BiosKey)}
    {out : AssemblyLisp.EvalState} {after : SourceNames} {result : Ptr} {events : List X86.BiosEvent}
    {evalCost : Nat} {ceiling : EvaluationCeiling} {caller : Frame}
    (execution : Execution options maxToken fits b world parsed root readEvents readCost replacement
      out after result events evalCost ceiling caller) :
    ∃ (sourceHost finalHost : HostWorld) (finalStore : StoreRecord) (finalMemory : Memory)
      (pending hits : I32) (dynamic : List (Nat × List X86.Byte)),
      sourceHost.output=readEvents.filterMap biosOutput ∧
      sourceHost.events=readEvents.map projectedReaderEvent ∧
      finalHost.output=events.filterMap biosOutput ∧
      finalHost.events=events.map projectedReaderEvent ∧
      RawRecordEvaluationState (Profiles.evaluator options).toEvaluatorRuntime
        (InitializedEvaluator.bounds options maxToken fits) out after (options.fuel-(readCost+evalCost))
        (BitVec.ofNat 32 (readCost+evalCost)) pending hits finalStore finalMemory dynamic := by
  obtain ⟨actions,s,m,w,pending,hits,dynamic,readRun,named,readEffects,encoded,growth,input,evaluation⟩:=execution
  obtain ⟨evalActions,s',m',w',pending',hits',dynamic',evalRun,finalNamed,heap,atoms,
    encoded',growth',effects,input'⟩:=evaluation
  refine ⟨w,w',s',m',pending',hits',dynamic',?_,?_,?_,?_,?_⟩
  · simpa only [initialHost,RecordParsedProgram.initialHost,List.nil_append] using readEffects.output
  · simpa only [initialHost,RecordParsedProgram.initialHost,List.nil_append] using readEffects.events
  · have output:=effects.output
    rw [(ParseBoundary.cleared w replacement).1,List.nil_append] at output
    exact output
  · have events:=effects.events
    rw [(ParseBoundary.cleared w replacement).2.1,List.nil_append] at events
    exact events
  · simpa only [Nat.sub_sub,←BitVec.ofNat_add] using finalNamed

end SectorLisp.WasmBridge.RepairedReader.RawParsedProgram
#print axioms SectorLisp.WasmBridge.RepairedReader.RawParsedProgram.certified_program
#print axioms SectorLisp.WasmBridge.RepairedReader.RawParsedProgram.Execution.observations

#print axioms SectorLisp.WasmBridge.RepairedReader.RawParsedProgram.read_fields_program
