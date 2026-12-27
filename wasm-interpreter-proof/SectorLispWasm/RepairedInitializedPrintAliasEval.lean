import SectorLispWasm.RepairedOriginalInitializedNativeRead
import SectorLispWasm.RepairedRawParsedProgram

set_option maxRecDepth 16384
set_option maxHeartbeats 0

namespace SectorLisp.WasmBridge.InitializedPrintAliasEval
open RepairedReader PrintAliasContext Wasm SlispCompiler.Wasm

private theorem compact_kept_zero {st out : Lisp.State}
    (kept : Lisp.Keeps st out) (fresh : FreshFrom st.heap st.next) :
    C.compactHeap out.heap st.next out.next 0=st.heap := by
  funext address
  by_cases old : address<st.next
  · simpa only [C.compactHeap,old,ite_true] using kept.2 address old
  · simp only [C.compactHeap,old,ite_false,Nat.add_zero]
    rw [fresh address (by omega)]

private theorem collect_atom {ceiling : EvaluationCeiling} {st : Lisp.State} {out : AssemblyLisp.EvalState}
    (kept : Lisp.Keeps st out.data) (fresh : FreshFrom st.heap st.next)
    (budget : out.data.next≤ceiling.heap) (symbol : Nat) :
    HeapCollectCost st.next out.data.heap out.data.next (.atom symbol) st.heap st.next (.atom symbol) 1 ∧
    RawSourceGcCompatibility ceiling st.next
      out (.atom symbol) st.heap st.next (.atom symbol) := by
  refine ⟨collect_kept_stopped kept fresh True.intro,?_,1,⟨out.data.heap,out.data.next,.atom symbol⟩,rfl,?_,?_,rfl,budget⟩
  · exact kept.1
  · simpa only [Nat.sub_self] using (compact_kept_zero kept fresh).symm
  · simp

/-- Construct the canonical PRINT/ATOM branch with exact20 ticks, including
    every temporary allocation, stopped source copy and per-node capacity.
    No future run or source-certificate premise is assumed. The original NIL
    alias branch remains available separately; this is not full correspondence. -/
theorem certified_atom_print {metadata : PrimitiveSourceMetadata} {ceiling : EvaluationCeiling}
    (st : AssemblyLisp.EvalState) (names : SourceNames) (payload : Ptr)
    (shell : Shell st payload) (spelling : names.spelling 47=some [69,81])
    (printer : metadata.printerNames (AssemblyLisp.alloc st (.atom 47) (.atom 0)) names.spelling)
    (budget : st.data.next+2≤ceiling.heap) (atoms : names.finish≤ceiling.atoms) :
    ∃ out events, RawRecordCertifiedEvalCost metadata ceiling st (.cell (st.data.next-1)) (.atom 0)
      out (.atom 4) events 20 names names ∧ out.data=st.data ∧
      events.filterMap biosOutput=[69,81] ∧ events.length=2 := by
  have resources (x : AssemblyLisp.EvalState) (bound : x.data.next≤st.data.next+2) :
      SourceNodeResources ceiling x names := ⟨by omega,atoms⟩
  let initial := AssemblyLisp.alloc st (.atom 47) (.atom 0)
  let registers := AssemblyPrinter.nameRegisters [69,81] ⟨28,X86.encodePtr (.atom 0)⟩
  let requests := AssemblyPrinter.nameRequests browserPrintContext [69,81]
  have child : PrintArgumentsCost browserPrintContext initial names.spelling (.cell st.data.next)
      (.atom 47) ⟨28,X86.encodePtr (.atom 0)⟩ registers requests 4 :=
    .nonempty (by simp) (.atom spelling (by simp))
  have ax : registers.ax=X86.encodePtr (.atom 3584) := AssemblyPrinter.name_eq_return _
  have valid : X86.PtrInHeap initial.data.next (.atom 3584) := by change 3584<32768;decide
  have eventCount : (requests.map X86.BiosEvent.teletype).length=2 := rfl
  let after := AssemblyPrinter.printedState st requests
  have printQuote : RawRecordCertifiedEvalCost metadata ceiling st (.cell 1) (.atom 0) st (.atom 47) [] 1 names names :=
    .quoted shell.quote shell.first (resources st (by omega))
  have args : RawRecordCertifiedEvlisCost metadata ceiling st (.cell 2) (.atom 0) initial (.cell st.data.next) [] 4 names names := by
    exact RawRecordCertifiedEvlisCost.cons (st:=st) (arguments:=.cell 2) (expression:=.cell 1) (savedTail:=.atom 0) (by simp) shell.printArgs printQuote (.nil st (.atom 0) names (resources st (by omega))) (resources initial (by change st.data.next+1≤st.data.next+2;omega))
  have applied : RawRecordCertifiedApplyCost metadata ceiling initial (.atom 28) (.cell st.data.next) (.atom 0)
      (AssemblyPrinter.printedState initial requests) (.atom 3584)
      (requests.map X86.BiosEvent.teletype) 5 names names := by
    apply RawRecordCertifiedApplyCost.print (p:=.atom 47) (rest:=.atom 0) (primitiveCost:=4) (by decide) (by simp [initial,AssemblyLisp.fetch,AssemblyLisp.alloc,Lisp.alloc,write])
    · exact ⟨rfl,printer,registers,requests,child,ax,valid,rfl,rfl⟩
    · change 3584<32768;decide
    · exact resources (AssemblyPrinter.printedState initial requests) (by change st.data.next+1≤st.data.next+2;omega)
  have kept : Lisp.Keeps st.data (AssemblyPrinter.printedState initial requests).data :=
    Lisp.alloc_keeps st.data (.atom 47) (.atom 0)
  obtain ⟨gc,gcCompatible⟩:=collect_atom kept shell.fresh (show (AssemblyPrinter.printedState initial requests).data.next≤ceiling.heap from by change st.data.next+1≤ceiling.heap;omega) 3584
  have stateEq : AssemblyLisp.collect (AssemblyPrinter.printedState initial requests) st.data.heap st.data.next=after := by
    cases st
    rfl
  have printedEval : RawRecordCertifiedEvalCost metadata ceiling st (.cell 3) (.atom 0) after (.atom 3584)
      (requests.map X86.BiosEvent.teletype) 11 names names := by
    have source := RawRecordCertifiedEvalCost.application (st:=st) (address:=3) shell.print (by decide) (by decide) args applied gc gcCompatible (resources (AssemblyLisp.collect (AssemblyPrinter.printedState initial requests) st.data.heap st.data.next) (by change st.data.next≤st.data.next+2;omega))
    simpa only [List.nil_append,stateEq] using source
  have payloadQuote : RawRecordCertifiedEvalCost metadata ceiling after (.cell (st.data.next-4)) (.atom 0)
      after payload [] 1 names names := .quoted shell.payloadQuote shell.payloadField (resources after (by change st.data.next≤st.data.next+2;omega))
  let tailState := AssemblyLisp.alloc after payload (.atom 0)
  have tailEval : RawRecordCertifiedEvlisCost metadata ceiling after (.cell (st.data.next-3)) (.atom 0)
      tailState (.cell st.data.next) [] 4 names names := by
    exact RawRecordCertifiedEvlisCost.cons (st:=after) (arguments:=.cell (st.data.next-3))
      (expression:=.cell (st.data.next-4)) (savedTail:=.atom 0) (by simp) shell.tail payloadQuote (.nil after (.atom 0) names (resources after (by change st.data.next≤st.data.next+2;omega))) (resources tailState (by change st.data.next+1≤st.data.next+2;omega))
  let valuesState := AssemblyLisp.alloc tailState (.atom 3584) (.cell st.data.next)
  have allArgs : RawRecordCertifiedEvlisCost metadata ceiling st (.cell (st.data.next-2)) (.atom 0)
      valuesState (.cell (st.data.next+1)) (requests.map X86.BiosEvent.teletype) 17 names names := by
    simpa [valuesState,tailState,after,AssemblyPrinter.printedState,AssemblyLisp.alloc,Lisp.alloc] using
      RawRecordCertifiedEvlisCost.cons (st:=st) (arguments:=.cell (st.data.next-2))
        (expression:=.cell 3) (savedTail:=.cell (st.data.next-3)) (by simp) shell.head printedEval tailEval (resources valuesState (by change st.data.next+1+1≤st.data.next+2;omega))
  have atomApply : RawRecordCertifiedApplyCost metadata ceiling valuesState (.atom 50) (.cell (st.data.next+1)) (.atom 0)
      valuesState (.atom 4) [] 1 names names := by
    apply RawRecordCertifiedApplyCost.atom (p:=.atom 3584) (rest:=.cell st.data.next) (by decide)
    · simp [valuesState,tailState,after,AssemblyPrinter.printedState,AssemblyLisp.fetch,AssemblyLisp.alloc,Lisp.alloc,write]
    · exact resources valuesState (by change st.data.next+1+1≤st.data.next+2;omega)
  have finalKept : Lisp.Keeps st.data valuesState.data :=
    Lisp.keeps_trans (Lisp.alloc_keeps st.data payload (.atom 0))
      (Lisp.alloc_keeps (Lisp.alloc st.data payload (.atom 0)) (.atom 3584) (.cell st.data.next))
  obtain ⟨finalGc,finalCompatible⟩:=collect_atom finalKept shell.fresh (show valuesState.data.next≤ceiling.heap from by change st.data.next+1+1≤ceiling.heap;omega) 4
  have source := RawRecordCertifiedEvalCost.application (st:=st) (address:=st.data.next-1) shell.root (by decide) (by decide) allArgs atomApply finalGc finalCompatible (resources (AssemblyLisp.collect valuesState st.data.heap st.data.next) (by change st.data.next≤st.data.next+2;omega))
  refine ⟨_,_,by simpa only [List.append_nil] using source,?_,rfl,eventCount⟩
  cases st
  rfl

abbrev options := RepairedReader.BrowserWarmup.defaults
abbrev world : X86.BiosWorld := ⟨PrintAliasInput.inputKeys,[]⟩
abbrev ceiling : EvaluationCeiling := ⟨10009,480⟩

/-- Derive the complete native evaluator's finite source certificate from the
    exact ORIGINAL initialized READ, not from a post-READ heap oracle. Original
    frozen fields and source READ remain separate from the reader-only raw map.
    The canonical branch returns T at20 ticks and emits exactly EQ; its final
    heap is the actual parsed heap. The original NIL alias remains admitted. -/
theorem initialized_source : ∃ parsed readEvents out events,
    ReadCost browserReaderContext (InitialSource.reader world)
      parsed (.cell 10006) readEvents 55057 ∧
    ReadRawFieldsCost browserReaderContext
      (readRawState (refreshRawFields (InitialSource.reader world))) (refreshRawFields parsed)
      (.cell 10006) readEvents 55057 ∧
    parsed.eval.data.next=10007 ∧ parsed.records=PrintAliasContext.observedNames.records ∧
    parsed.finish=480 ∧ parsed.eval.world.keys=[] ∧
    RawRecordCertifiedEvalCost RecordConcrete.carriedMetadata ceiling
      (ParseBoundary.source (refreshRawFields parsed).eval (some [])) (.cell 10006) (.atom 0)
      out (.atom 4) events 20 (.ofReader (refreshRawFields parsed)) (.ofReader (refreshRawFields parsed)) ∧
    out.data=parsed.eval.data ∧ events.filterMap biosOutput=[69,81] ∧ events.length=2 := by
  obtain ⟨parsed,readEvents,read,count,records,finish,keys,shell⟩:=PrintAliasReadAssembly.original_read
  let fields := rawFields (recordByte (InitialSource.reader world).records)
  have transported := ReadAtomicFrame.read_cost_fields browserReaderContext fields read
  have start : ReadAtomicFrame.withFields fields (InitialSource.reader world)=
      readRawState (refreshRawFields (InitialSource.reader world)) := rfl
  have raw : ReadRawFieldsCost browserReaderContext
      (readRawState (refreshRawFields (InitialSource.reader world))) (refreshRawFields parsed)
      (.cell 10006) readEvents 55057 := ⟨ReadAtomicFrame.withFields fields parsed,by simpa only [start] using transported,rfl⟩
  have rawShell : Shell (ParseBoundary.source (refreshRawFields parsed).eval (some [])) (.cell 10001) := by
    rcases shell with ⟨a,b,c,d,e,f,g,h,i,fresh,large⟩
    exact ⟨a,b,c,d,e,f,g,h,i,fresh,large⟩
  have namesEq : SourceNames.ofReader (refreshRawFields parsed)=PrintAliasContext.observedNames := by
    change (⟨parsed.records,parsed.finish⟩:SourceNames)=_
    rw [records,finish]
    rfl
  obtain ⟨out,events,certified,data,output,length⟩:=certified_atom_print
    (metadata:=RecordConcrete.carriedMetadata) (ceiling:=ceiling)
    (ParseBoundary.source (refreshRawFields parsed).eval (some [])) (.ofReader (refreshRawFields parsed))
    (.cell 10001) rawShell (by rw [namesEq];exact observed_eq_spelling) (by trivial)
    (by change parsed.eval.data.next+2≤10009;rw [count];decide)
    (by change parsed.finish≤480;rw [finish];exact Nat.le_refl _)
  refine ⟨parsed,readEvents,out,events,read,raw,count,records,finish,keys,?_,data,output,length⟩
  simpa only [ParseBoundary.source,refreshRawFields,count,show 10007-1=10006 from rfl] using certified

/-- Discharge every scalar queue/fuel/heap/atom/host duty for the actual
    full READ55057 plus Eval20 under untouched default browser limits. -/
theorem conditions (parsed : AssemblyReader.ReaderState) (count : parsed.eval.data.next=10007)
    (finish : parsed.finish=480) (events : List X86.BiosEvent) (length : events.length=2) :
    RawParsedProgram.Conditions options 20032 world (refreshRawFields parsed) 55057 (some []) events 20 ceiling := by
  constructor
  · change parsed.eval.data.next≤10009;rw [count];decide
  · change 10009≤1000000;decide
  · change parsed.finish≤480;rw [finish];exact Nat.le_refl _
  · change 478≤480;decide
  · change 480≤32768;decide
  · change PrintAliasInput.inputKeys.length≤20032
    rw [PrintAliasInput.input_length];exact Nat.le_refl _
  · change PrintAliasInput.inputKeys.length+55057≤1000000
    rw [PrintAliasInput.input_length];decide
  · exact PrintAliasInput.input_valid
  · change (0:Nat)≤20032;decide
  · change 0+55057+20≤1000000;decide
  · intro key member
    change key∈([]:List X86.BiosKey) at member
    cases member
  · change (events.filterMap biosOutput).length+0≤262144
    have bound := List.length_filterMap_le biosOutput events
    rw [length] at bound
    omega
  · change events.length+0≤524288
    rw [length];decide

/-- Construct both actual READ31 and Eval22 calls from the exact input and
    verified one-page initialized memory, with the real intervening parse host
    boundary, T result, EQ output, fuel944923/steps55077 and full raw state.
    No successful machine run, post-READ heap or evaluator certificate is a
    premise. This concrete initialized execution does not discharge the full
    original metadata/mixed-GC/alias/host/successfailure correspondence. -/
theorem initialized_read_eval (b : HostBindings) (caller : Frame)
    (instanceEq : caller.inst=RepairedInitialization.inst) :
    ∃ parsed readEvents out events,
      ReadCost browserReaderContext (InitialSource.reader world)
        parsed (.cell 10006) readEvents 55057 ∧
      parsed.eval.data.next=10007 ∧ parsed.records=PrintAliasContext.observedNames.records ∧
      parsed.finish=480 ∧ parsed.eval.world.keys=[] ∧
      out.data=parsed.eval.data ∧ events.filterMap biosOutput=[69,81] ∧ events.length=2 ∧
      AssemblyLisp.Eval (rawPrimitiveEffects RecordConcrete.carriedMetadata)
        (ParseBoundary.source (refreshRawFields parsed).eval (some [])) (.cell 10006) (.atom 0)
        out (.atom 4) events ∧
      RawParsedProgram.Execution options 20032 (by decide) b world (refreshRawFields parsed)
        (.cell 10006) readEvents 55057 (some []) out (.ofReader (refreshRawFields parsed))
        (.atom 4) events 20 ceiling caller := by
  obtain ⟨parsed,readEvents,out,events,read,raw,count,records,finish,keys,certified,data,output,length⟩:=initialized_source
  obtain ⟨_,source,execution⟩:=RawParsedProgram.certified_program options 20032 (by decide) world raw
    (some []) RecordConcrete.carriedMetadata ceiling certified (conditions parsed count finish events length)
    b caller instanceEq
  exact ⟨parsed,readEvents,out,events,read,count,records,finish,keys,data,output,length,source,execution⟩

/-- Read and evaluator observations stay separated by the actual host boundary.
    The final full raw state has exact combined fuel944923/steps55077 and the
    actual parsed heap; the cleared evaluator output is exactly EQ. -/
theorem initialized_observations (b : HostBindings) (caller : Frame)
    (instanceEq : caller.inst=RepairedInitialization.inst) :
    ∃ (parsed : AssemblyReader.ReaderState) (readEvents : List X86.BiosEvent)
      (out : AssemblyLisp.EvalState) (events : List X86.BiosEvent) (sourceHost finalHost : HostWorld) (finalStore : StoreRecord)
      (finalMemory : Memory) (pending hits : I32) (dynamic : List (Nat × List X86.Byte)),
      ReadCost browserReaderContext (InitialSource.reader world) parsed (.cell 10006) readEvents 55057 ∧
      parsed.eval.data.next=10007 ∧ parsed.records=PrintAliasContext.observedNames.records ∧
      parsed.finish=480 ∧ parsed.eval.world.keys=[] ∧ out.data=parsed.eval.data ∧
      RawParsedProgram.Execution options 20032 (by decide) b world (refreshRawFields parsed)
        (.cell 10006) readEvents 55057 (some []) out (.ofReader (refreshRawFields parsed))
        (.atom 4) events 20 ceiling caller ∧
      sourceHost.output=readEvents.filterMap biosOutput ∧
      sourceHost.events=readEvents.map projectedReaderEvent ∧
      finalHost.output=[69,81] ∧ finalHost.events=events.map projectedReaderEvent ∧ events.length=2 ∧
      RawRecordEvaluationState (Profiles.evaluator options).toEvaluatorRuntime
        (InitializedEvaluator.bounds options 20032 (by decide)) out (.ofReader (refreshRawFields parsed))
        944923 (BitVec.ofNat 32 55077) pending hits finalStore finalMemory dynamic := by
  obtain ⟨parsed,readEvents,out,events,read,count,records,finish,keys,data,output,length,source,execution⟩:=
    initialized_read_eval b caller instanceEq
  obtain ⟨sourceHost,finalHost,finalStore,finalMemory,pending,hits,dynamic,
    sourceOutput,sourceEvents,finalOutput,finalEvents,state⟩:=RawParsedProgram.Execution.observations execution
  refine ⟨parsed,readEvents,out,events,sourceHost,finalHost,finalStore,finalMemory,pending,hits,dynamic,
    read,count,records,finish,keys,data,execution,sourceOutput,sourceEvents,?_,finalEvents,length,?_⟩
  · exact finalOutput.trans output
  · exact state

/-- Connect actual native36 warmup and the complete native31/22 execution
    through the exact fuel/steps/rules restoration boundary. All three calls
    are constructed, with default limits, exact original input and full returned
    state. Full intended original correspondence remains a separate open goal. -/
theorem initialized_warmup_read_eval (b : HostBindings) (caller : Frame)
    (instanceEq : caller.inst=RepairedInitialization.inst) :
    ∃ warmupActions parsed readEvents out events,
      BrowserRun b warmupActions
        ⟨RepairedReader.BrowserWarmup.prepared options,caller,[.basic (.call 36)],RawParsedProgram.initialHost world⟩
        ⟨RepairedReader.BrowserWarmup.warmed options,caller,[const32 0],hitWorld (RawParsedProgram.initialHost world) 0⟩ ∧
      RepairedReader.BrowserWarmup.restored options=
        writeGlobal (writeGlobal (RepairedReader.BrowserWarmup.warmed options) 3 ⟨.mut,.int32 0⟩
          (.int32 (BitVec.ofNat 32 options.fuel))) 4 ⟨.mut,.int32 1⟩ (.int32 0) ∧
      RepairedReader.BrowserWarmup.restoreWorld (hitWorld (RawParsedProgram.initialHost world) 0)=
        RawParsedProgram.initialHost world ∧
      ReadCost browserReaderContext (InitialSource.reader world) parsed (.cell 10006) readEvents 55057 ∧
      parsed.eval.data.next=10007 ∧ parsed.records=PrintAliasContext.observedNames.records ∧ parsed.finish=480 ∧
      parsed.eval.world.keys=[] ∧ out.data=parsed.eval.data ∧ events.filterMap biosOutput=[69,81] ∧ events.length=2 ∧
      RawParsedProgram.Execution options 20032 (by decide) b world (refreshRawFields parsed)
        (.cell 10006) readEvents 55057 (some []) out (.ofReader (refreshRawFields parsed))
        (.atom 4) events 20 ceiling caller := by
  obtain ⟨warmupActions,warmup,warmupState⟩:=RepairedReader.BrowserWarmup.native_run options b
    (RawParsedProgram.initialHost world) caller instanceEq
  obtain ⟨parsed,readEvents,out,events,read,count,records,finish,keys,data,output,length,source,execution⟩:=
    initialized_read_eval b caller instanceEq
  refine ⟨warmupActions,parsed,readEvents,out,events,warmup,rfl,?_,read,count,records,finish,
    keys,data,output,length,execution⟩
  rw [RepairedReader.BrowserWarmup.restore_world]
  rfl

end SectorLisp.WasmBridge.InitializedPrintAliasEval
#print axioms SectorLisp.WasmBridge.InitializedPrintAliasEval.certified_atom_print

#print axioms SectorLisp.WasmBridge.InitializedPrintAliasEval.initialized_source
#print axioms SectorLisp.WasmBridge.InitializedPrintAliasEval.conditions
#print axioms SectorLisp.WasmBridge.InitializedPrintAliasEval.initialized_read_eval

#print axioms SectorLisp.WasmBridge.InitializedPrintAliasEval.initialized_observations
#print axioms SectorLisp.WasmBridge.InitializedPrintAliasEval.initialized_warmup_read_eval
