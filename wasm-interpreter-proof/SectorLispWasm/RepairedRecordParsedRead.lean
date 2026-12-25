import SectorLispWasm.RepairedRecordParseBoundary
import SectorLispWasm.RepairedRecordInitializedCorrectness
import SectorLispWasm.RepairedRecordReadValue

namespace SectorLisp.WasmBridge.RepairedReader.RecordParsedProgram
open Wasm SlispCompiler.Wasm
abbrev Options := SectorLisp.WasmBridge.BrowserWarmup.Options

/-- Fresh host input() before source parsing, with constructor-cleared observations. -/
def initialHost (world : X86.BiosWorld) : HostWorld :=
  {keys:=world.keys.map (fun key=>extendedByte key.ascii)}

/-- Scalar SOURCE/host resource duties for source parsing followed by evaluation.
No actual successor state, machine execution or child correctness is supplied. -/
structure Conditions (options : Options) (maxToken : Nat) (world : X86.BiosWorld)
    (parsed : AssemblyReader.ReaderState) (readCost : Nat) (replacement : Option (List X86.BiosKey))
    (events : List X86.BiosEvent) (evalCost : Nat) (ceiling : EvaluationCeiling) : Prop where
  heap : parsed.eval.data.next≤ceiling.heap
  heapSpace : ceiling.heap≤options.heapLimit
  atoms : parsed.finish≤ceiling.atoms
  initialAtoms : 478≤ceiling.atoms
  atomSpace : ceiling.atoms≤options.atomLimit
  sourceQueue : world.keys.length≤maxToken
  sourceFuel : world.keys.length+readCost≤options.fuel
  sourceValid : ∀ key∈world.keys,key.scan=0 ∧ key.ascii.toNat≤127
  queue : (ParseBoundary.source parsed.eval replacement).world.keys.length≤maxToken
  fuel : (ParseBoundary.source parsed.eval replacement).world.keys.length+readCost+evalCost≤options.fuel
  valid : ∀ key∈(ParseBoundary.source parsed.eval replacement).world.keys,key.scan=0 ∧ key.ascii.toNat≤127
  output : (events.filterMap biosOutput).length+
    ((ParseBoundary.source parsed.eval replacement).world.keys.flatMap
      (AssemblyReader.keyRequests browserReaderContext)).length≤262144
  eventRoom : events.length+((ParseBoundary.source parsed.eval replacement).world.keys.flatMap
    (AssemblyReader.keyEvents browserReaderContext)).length≤524288

theorem requests_bound (keys : List X86.BiosKey) :
    (keys.flatMap (AssemblyReader.keyRequests browserReaderContext)).length≤2*keys.length := by
  induction keys with
  | nil => simp
  | cons key keys ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    have bound : (AssemblyReader.keyRequests browserReaderContext key).length≤2 := by
      unfold AssemblyReader.keyRequests; split <;> simp
    omega

theorem events_bound (keys : List X86.BiosKey) :
    (keys.flatMap (AssemblyReader.keyEvents browserReaderContext)).length≤3*keys.length := by
  induction keys with
  | nil => simp
  | cons key keys ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    have bound : (AssemblyReader.keyEvents browserReaderContext key).length≤3 := by
      unfold AssemblyReader.keyEvents AssemblyReader.keyRequests; split <;> simp
    omega

set_option maxRecDepth 4096 in
/-- Outer READ returns the FULL evaluator state and source names, not just a root.
Every scanner allocation and all represented memory are derived from one-page initialization. -/
theorem initialized_read_record (options : Options) (maxToken : Nat) (fits : maxToken<32768)
    (world : X86.BiosWorld) {parsed : AssemblyReader.ReaderState} {root : Ptr}
    {readEvents : List X86.BiosEvent} {readCost : Nat}
    (source : ReadFieldsCost browserReaderContext (readRawState (AssemblyReader.refreshFields (InitialSource.reader world))) parsed root readEvents readCost)
    (replacement : Option (List X86.BiosKey)) (events : List X86.BiosEvent) (evalCost : Nat)
    (ceiling : EvaluationCeiling) (conditions : Conditions options maxToken world parsed readCost replacement events evalCost ceiling)
    (b : HostBindings) (caller : Frame) (instanceEq : caller.inst=RepairedInitialization.inst) :
    RecordEvaluationResult (Profiles.evaluator options).toEvaluatorRuntime
      (InitializedEvaluator.bounds options maxToken fits) b parsed.eval (.ofReader parsed) root readEvents
      readCost ceiling [.basic (.call 31)] options.fuel 0 (BrowserWarmup.restored options) caller
      InitialData.memory (initialHost world) := by
  obtain ⟨old,read,rfl⟩:=source
  obtain ⟨consumed,observations,_,_⟩:=read_cost_observations browserReaderContext read
  have readSize : readEvents.length≤3*world.keys.length := by
    rw [observations.events]
    have h:=events_bound (world.keys.take consumed)
    have taken : (world.keys.take consumed).length≤world.keys.length := by
      rw [List.length_take]; exact Nat.min_le_right _ _
    change ((world.keys.take consumed).flatMap (AssemblyReader.keyEvents browserReaderContext)).length≤_
    omega
  have outputSize : (readEvents.filterMap biosOutput).length≤readEvents.length := List.length_filterMap_le biosOutput readEvents
  have reqSize:=requests_bound world.keys
  have evSize:=events_bound world.keys
  have queueSize:=conditions.sourceQueue
  have inputs := InitializedEvaluator.record_inputs options maxToken fits world readEvents readCost ceiling caller
    (initialHost world) conditions.heapSpace conditions.initialAtoms conditions.atomSpace
    conditions.sourceQueue conditions.sourceFuel instanceEq (by rfl) conditions.sourceValid (by rfl)
    (by simp only [initialHost,List.length_nil,Nat.zero_add]; omega)
    (by simp only [initialHost,List.length_nil,Nat.zero_add]; omega)
  obtain ⟨actions,s',m',w',dynamic',run,state,encoded,growth,effects,input⟩:=
    record_read_value_correct (Profiles.evaluator options).toEvaluatorRuntime
      (InitializedEvaluator.bounds options maxToken fits) b ⟨old,read,rfl⟩ options.fuel 0 0 0
      (BrowserWarmup.restored options) InitialData.memory caller (initialHost world) [] inputs.state inputs.limits
      (Nat.le_trans conditions.heap conditions.heapSpace) (Nat.le_trans conditions.atoms conditions.atomSpace)
      conditions.sourceQueue conditions.sourceFuel instanceEq (by rfl) conditions.sourceValid (by rfl)
      inputs.outputRoom inputs.eventRoom
  exact ⟨actions,s',m',w',extendedByte (AssemblyReader.refreshFields old).pending,0,dynamic',run,state,
    conditions.heap,conditions.atoms,encoded,growth,effects,input⟩

/-- Derive all evaluator entry duties from the actual parsed reader post-state,
the two host global resets and the source/runtime stream boundary. -/
theorem evaluation_inputs (options : Options) (maxToken : Nat) (fits : maxToken<32768)
    (world : X86.BiosWorld) (parsed : AssemblyReader.ReaderState) (readCost : Nat)
    (replacement : Option (List X86.BiosKey)) (events : List X86.BiosEvent) (evalCost : Nat)
    (ceiling : EvaluationCeiling) (conditions : Conditions options maxToken world parsed readCost replacement events evalCost ceiling)
    (s : StoreRecord) (m : Memory) (w : HostWorld) (pending hits : I32)
    (dynamic : List (Nat × List X86.Byte)) (caller : Frame)
    (named : RecordEvaluationState (Profiles.evaluator options).toEvaluatorRuntime
      (InitializedEvaluator.bounds options maxToken fits) parsed.eval (.ofReader parsed)
      (options.fuel-readCost) (BitVec.ofNat 32 readCost) pending hits s m dynamic)
    (compatible : ScanInput w parsed.eval.world.keys) (mutations : w.mutations=[])
    (instanceEq : caller.inst=RepairedInitialization.inst) :
    RecordEvaluationInputs (Profiles.evaluator options).toEvaluatorRuntime
      (InitializedEvaluator.bounds options maxToken fits) (ParseBoundary.source parsed.eval replacement)
      events evalCost ceiling (.ofReader parsed) (options.fuel-readCost) (BitVec.ofNat 32 readCost) 0 hits
      (ParseBoundary.store (Profiles.evaluator options).toEvaluatorRuntime s
        (BitVec.ofNat 32 parsed.eval.cache.toNat) pending) caller m (ParseBoundary.host w replacement) dynamic := by
  refine ⟨ParseBoundary.record_state named replacement,?_,conditions.heap,conditions.heapSpace,
    conditions.atoms,conditions.atomSpace,conditions.queue,?_,instanceEq,
    ParseBoundary.input compatible replacement,conditions.valid,?_,?_,?_⟩
  · refine ⟨fits,Nat.le_refl _,options.atomBound,?_⟩
    change options.atomLimit≤cellAddress options.heapLimit
    have h:=options.atomBound; unfold cellAddress; omega
  · have h:=conditions.fuel; omega
  · rw [(ParseBoundary.cleared w replacement).2.2.2]; exact mutations
  · rw [(ParseBoundary.cleared w replacement).1]; simpa only [List.length_nil,Nat.zero_add] using conditions.output
  · rw [(ParseBoundary.cleared w replacement).2.1]; simpa only [List.length_nil,Nat.zero_add] using conditions.eventRoom

end SectorLisp.WasmBridge.RepairedReader.RecordParsedProgram
#print axioms SectorLisp.WasmBridge.RepairedReader.RecordParsedProgram.initialized_read_record
#print axioms SectorLisp.WasmBridge.RepairedReader.RecordParsedProgram.evaluation_inputs

#print axioms SectorLisp.WasmBridge.RepairedReader.RecordParsedProgram.requests_bound
#print axioms SectorLisp.WasmBridge.RepairedReader.RecordParsedProgram.events_bound
