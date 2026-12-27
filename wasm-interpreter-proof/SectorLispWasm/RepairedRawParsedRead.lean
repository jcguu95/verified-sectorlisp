import SectorLispWasm.RepairedRawEvaluationSimulation
import SectorLispWasm.RepairedRecordParsedRead
import SectorLispWasm.RepairedRawParseBoundary
import SectorLispWasm.RepairedRawStateFromRecord
import SectorLispWasm.RepairedRawApplyRead

namespace SectorLisp.WasmBridge.RepairedReader.RawParsedProgram
open Wasm SlispCompiler.Wasm
abbrev Options := RecordParsedProgram.Options
abbrev Conditions := RecordParsedProgram.Conditions
abbrev initialHost := RecordParsedProgram.initialHost
abbrev requests_bound := RecordParsedProgram.requests_bound
abbrev events_bound := RecordParsedProgram.events_bound

set_option maxRecDepth 4096 in
/-- Outer READ returns the FULL evaluator state and source names, not just a root.
Every scanner allocation and all represented memory are derived from one-page initialization. -/
theorem initialized_read_record (options : Options) (maxToken : Nat) (fits : maxToken<32768)
    (world : X86.BiosWorld) {parsed : AssemblyReader.ReaderState} {root : Ptr}
    {readEvents : List X86.BiosEvent} {readCost : Nat}
    (source : ReadRawFieldsCost browserReaderContext (readRawState (refreshRawFields (InitialSource.reader world))) parsed root readEvents readCost)
    (replacement : Option (List X86.BiosKey)) (events : List X86.BiosEvent) (evalCost : Nat)
    (ceiling : EvaluationCeiling) (conditions : Conditions options maxToken world parsed readCost replacement events evalCost ceiling)
    (b : HostBindings) (caller : Frame) (instanceEq : caller.inst=RepairedInitialization.inst) :
    RawRecordEvaluationResult (Profiles.evaluator options).toEvaluatorRuntime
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
    (by simp only [initialHost,RecordParsedProgram.initialHost,List.length_nil,Nat.zero_add]; omega)
    (by simp only [initialHost,RecordParsedProgram.initialHost,List.length_nil,Nat.zero_add]; omega)
  obtain ⟨actions,s',m',w',dynamic',run,state,encoded,growth,effects,input⟩:=
    raw_read_fields_value_correct (Profiles.evaluator options).toEvaluatorRuntime
      (InitializedEvaluator.bounds options maxToken fits) b ⟨old,read,rfl⟩ options.fuel 0 0 0
      (BrowserWarmup.restored options) InitialData.memory caller (initialHost world) [] inputs.state.toRaw inputs.limits
      (Nat.le_trans conditions.heap conditions.heapSpace) (Nat.le_trans conditions.atoms conditions.atomSpace)
      conditions.sourceQueue conditions.sourceFuel instanceEq (by rfl) conditions.sourceValid (by rfl)
      inputs.outputRoom inputs.eventRoom
  exact ⟨actions,s',m',w',extendedByte (refreshRawFields old).pending,0,dynamic',run,state,
    conditions.heap,conditions.atoms,encoded,growth,effects,input⟩

/-- Derive all evaluator entry duties from the actual parsed reader post-state,
the two host global resets and the source/runtime stream boundary. -/
theorem evaluation_inputs (options : Options) (maxToken : Nat) (fits : maxToken<32768)
    (world : X86.BiosWorld) (parsed : AssemblyReader.ReaderState) (readCost : Nat)
    (replacement : Option (List X86.BiosKey)) (events : List X86.BiosEvent) (evalCost : Nat)
    (ceiling : EvaluationCeiling) (conditions : Conditions options maxToken world parsed readCost replacement events evalCost ceiling)
    (s : StoreRecord) (m : Memory) (w : HostWorld) (pending hits : I32)
    (dynamic : List (Nat × List X86.Byte)) (caller : Frame)
    (named : RawRecordEvaluationState (Profiles.evaluator options).toEvaluatorRuntime
      (InitializedEvaluator.bounds options maxToken fits) parsed.eval (.ofReader parsed)
      (options.fuel-readCost) (BitVec.ofNat 32 readCost) pending hits s m dynamic)
    (compatible : ScanInput w parsed.eval.world.keys) (mutations : w.mutations=[])
    (instanceEq : caller.inst=RepairedInitialization.inst) :
    RawRecordEvaluationInputs (Profiles.evaluator options).toEvaluatorRuntime
      (InitializedEvaluator.bounds options maxToken fits) (ParseBoundary.source parsed.eval replacement)
      events evalCost ceiling (.ofReader parsed) (options.fuel-readCost) (BitVec.ofNat 32 readCost) 0 hits
      (ParseBoundary.store (Profiles.evaluator options).toEvaluatorRuntime s
        (BitVec.ofNat 32 parsed.eval.cache.toNat) pending) caller m (ParseBoundary.host w replacement) dynamic := by
  refine ⟨ParseBoundary.raw_record_state named replacement,?_,conditions.heap,conditions.heapSpace,
    conditions.atoms,conditions.atomSpace,conditions.queue,?_,instanceEq,
    ParseBoundary.input compatible replacement,conditions.valid,?_,?_,?_⟩
  · refine ⟨fits,Nat.le_refl _,options.atomBound,?_⟩
    change options.atomLimit≤cellAddress options.heapLimit
    have h:=options.atomBound; unfold cellAddress; omega
  · have h:=conditions.fuel; omega
  · rw [(ParseBoundary.cleared w replacement).2.2.2]; exact mutations
  · rw [(ParseBoundary.cleared w replacement).1]; simpa only [List.length_nil,Nat.zero_add] using conditions.output
  · rw [(ParseBoundary.cleared w replacement).2.1]; simpa only [List.length_nil,Nat.zero_add] using conditions.eventRoom

end SectorLisp.WasmBridge.RepairedReader.RawParsedProgram
#print axioms SectorLisp.WasmBridge.RepairedReader.RawParsedProgram.initialized_read_record
#print axioms SectorLisp.WasmBridge.RepairedReader.RawParsedProgram.evaluation_inputs
