import SectorLispWasm.RepairedReadAtomicFrame
import SectorLispWasm.RepairedPrintAliasReadAssembly
import SectorLispWasm.RepairedRawParsedRead

set_option maxRecDepth 16384
set_option maxHeartbeats 0

namespace SectorLisp.WasmBridge.OriginalInitializedNativeRead
open X86 AssemblyReader RepairedReader Wasm SlispCompiler.Wasm

abbrev world : BiosWorld := ⟨PrintAliasInput.inputKeys,[]⟩
abbrev options := RepairedReader.BrowserWarmup.defaults
abbrev ceiling : EvaluationCeiling := ⟨10007,480⟩

/-- The exact ORIGINAL initialized source READ also supplies the reader-only
    field-transformed certificate required by native31. Its final raw field
    map is explicit; the original frozen-field state and evaluator are retained
    separately. No complete READ or target run is assumed. -/
theorem read_source : ∃ parsed events,
    ReadCost browserReaderContext (InitialSource.reader world) parsed (.cell 10006) events 55057 ∧
    ReadRawFieldsCost browserReaderContext (readRawState (refreshRawFields (InitialSource.reader world)))
      (refreshRawFields parsed) (.cell 10006) events 55057 ∧
    parsed.eval.data.next=10007 ∧ parsed.records=PrintAliasContext.observedNames.records ∧
    parsed.finish=480 ∧ parsed.eval.world.keys=[] := by
  obtain ⟨parsed,events,read,count,records,finish,keys,shell⟩:=PrintAliasReadAssembly.original_read
  let fields := rawFields (recordByte (InitialSource.reader world).records)
  have transported := ReadAtomicFrame.read_cost_fields browserReaderContext fields read
  have start : ReadAtomicFrame.withFields fields (InitialSource.reader world)=
      readRawState (refreshRawFields (InitialSource.reader world)) := rfl
  refine ⟨parsed,events,read,⟨ReadAtomicFrame.withFields fields parsed,?_,rfl⟩,
    count,records,finish,keys⟩
  simpa only [start] using transported

/-- Every scalar source/host condition for this native READ is discharged
    under unchanged default limits. The bound20032 covers the actual entire
    input, not only a chosen short token; no source or target execution is a duty. -/
theorem conditions (parsed : ReaderState) (count : parsed.eval.data.next=10007)
    (finish : parsed.finish=480) :
    RawParsedProgram.Conditions options 20032 world (refreshRawFields parsed) 55057 (some []) [] 0 ceiling := by
  constructor
  · change parsed.eval.data.next≤10007
    rw [count]
    exact Nat.le_refl _
  · change 10007≤1000000
    decide
  · change parsed.finish≤480
    rw [finish]
    exact Nat.le_refl _
  · change 478≤480
    decide
  · change 480≤32768
    decide
  · change PrintAliasInput.inputKeys.length≤20032
    rw [PrintAliasInput.input_length]
    exact Nat.le_refl _
  · change PrintAliasInput.inputKeys.length+55057≤1000000
    rw [PrintAliasInput.input_length]
    decide
  · exact PrintAliasInput.input_valid
  · change (0:Nat)≤20032
    decide
  · change 0+55057+0≤1000000
    decide
  · intro key member
    change key∈([]:List BiosKey) at member
    cases member
  · change (0:Nat)≤262144
    decide
  · change (0:Nat)≤524288
    decide

/-- Construct the actual complete native31 READ from the verified restored
    one-page initialized store, with untouched default limits and exact input.
    Preserve the original source certificate and full returned raw evaluator
    state, fuel944943/steps55057, memory growth, ordered BIOS effects and stream.
    The full constructor/warmup/Eval composition and intended correspondence
    remain separate; no future machine run or represented post-state is assumed. -/
theorem initialized_native_read (b : HostBindings) (caller : Frame)
    (instanceEq : caller.inst=RepairedInitialization.inst) :
    ∃ parsed events,
      ReadCost browserReaderContext (InitialSource.reader world) parsed (.cell 10006) events 55057 ∧
      parsed.eval.data.next=10007 ∧ parsed.records=PrintAliasContext.observedNames.records ∧
      parsed.finish=480 ∧ parsed.eval.world.keys=[] ∧
      RawRecordEvaluationResult (Profiles.evaluator options).toEvaluatorRuntime
        (InitializedEvaluator.bounds options 20032 (by decide)) b (refreshRawFields parsed).eval
        (.ofReader (refreshRawFields parsed)) (.cell 10006) events 55057 ceiling [.basic (.call 31)]
        options.fuel 0 (RepairedReader.BrowserWarmup.restored options) caller InitialData.memory
        (RawParsedProgram.initialHost world) := by
  obtain ⟨parsed,events,read,raw,count,records,finish,keys⟩:=read_source
  have native := RawParsedProgram.initialized_read_record options 20032 (by decide) world raw
    (some []) [] 0 ceiling (conditions parsed count finish) b caller instanceEq
  exact ⟨parsed,events,read,count,records,finish,keys,native⟩

/-- The actual run36 warmup and complete initialized READ31 are connected
    by the exact host fuel/steps writes and rule reset, retaining the same
    initialized memory/caller and default settings. These are two actual native
    calls with an explicit JavaScript boundary, not an invented combined call.
    Subsequent evaluator execution and full intended correspondence remain open. -/
theorem initialized_warmup_read (b : HostBindings) (caller : Frame)
    (instanceEq : caller.inst=RepairedInitialization.inst) :
    ∃ warmupActions parsed events,
      BrowserRun b warmupActions
        ⟨RepairedReader.BrowserWarmup.prepared options,caller,[.basic (.call 36)],
          RawParsedProgram.initialHost world⟩
        ⟨RepairedReader.BrowserWarmup.warmed options,caller,[const32 0],
          hitWorld (RawParsedProgram.initialHost world) 0⟩ ∧
      RepairedReader.BrowserWarmup.restored options=
        writeGlobal (writeGlobal (RepairedReader.BrowserWarmup.warmed options) 3 ⟨.mut,.int32 0⟩
          (.int32 (BitVec.ofNat 32 options.fuel))) 4 ⟨.mut,.int32 1⟩ (.int32 0) ∧
      RepairedReader.BrowserWarmup.restoreWorld (hitWorld (RawParsedProgram.initialHost world) 0)=
        RawParsedProgram.initialHost world ∧
      ReadCost browserReaderContext (InitialSource.reader world) parsed (.cell 10006) events 55057 ∧
      parsed.eval.data.next=10007 ∧ parsed.records=PrintAliasContext.observedNames.records ∧
      parsed.finish=480 ∧ parsed.eval.world.keys=[] ∧
      RawRecordEvaluationResult (Profiles.evaluator options).toEvaluatorRuntime
        (InitializedEvaluator.bounds options 20032 (by decide)) b (refreshRawFields parsed).eval
        (.ofReader (refreshRawFields parsed)) (.cell 10006) events 55057 ceiling [.basic (.call 31)]
        options.fuel 0 (RepairedReader.BrowserWarmup.restored options) caller InitialData.memory
        (RawParsedProgram.initialHost world) := by
  obtain ⟨warmupActions,warmup,warmupState⟩:=RepairedReader.BrowserWarmup.native_run options b
    (RawParsedProgram.initialHost world) caller instanceEq
  obtain ⟨parsed,events,read,count,records,finish,keys,native⟩:=initialized_native_read b caller instanceEq
  refine ⟨warmupActions,parsed,events,warmup,rfl,?_,read,count,records,finish,keys,native⟩
  rw [RepairedReader.BrowserWarmup.restore_world]
  rfl

end SectorLisp.WasmBridge.OriginalInitializedNativeRead
#print axioms SectorLisp.WasmBridge.OriginalInitializedNativeRead.read_source
#print axioms SectorLisp.WasmBridge.OriginalInitializedNativeRead.conditions
#print axioms SectorLisp.WasmBridge.OriginalInitializedNativeRead.initialized_native_read

#print axioms SectorLisp.WasmBridge.OriginalInitializedNativeRead.initialized_warmup_read
