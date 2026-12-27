import SectorLispWasm.RepairedPartialFieldLift
import SectorLispWasm.RepairedOriginalSourceGcThenEq
import SectorLispWasm.InitialSource

set_option maxRecDepth 16384

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm

/-- Every defined atomic pair has atom-valued fields; no claim is made about
    undefined atomic offsets, raw cell fields, or allocation of heap cells. -/
def AtomFields (st : AssemblyLisp.EvalState) : Prop :=
  ∀ symbol p q, st.atomicFields symbol=some (p,q) →
    ∃ a b, p=.atom a ∧ q=.atom b

/-- The actual original initialized frozen source map has atom-only fields. -/
theorem initial_atom_fields (world : X86.BiosWorld) : AtomFields (InitialSource.state world) := by
  intro symbol p q found
  obtain ⟨_,_,_,head,tail⟩:=(InitialSource.atomic_fields_iff symbol p q).mp found
  exact ⟨_,_,head,tail⟩

/-- The same actual initialized memory derives inclusion for the entire
    original frozen field domain against all original ordered records. -/
theorem initial_field_inclusion (world : X86.BiosWorld) :
    PartialFieldLift.Included (InitialSource.state world)
      (SourceNames.ofReader (InitialSource.reader world)) := by
  have names:=RepairedReader.initial_memory BrowserWarmup.defaults
  have bytes : ∀ address, address<32768 → memoryView InitialData.memory.data address=
      recordByte (InitialSource.reader world).records address := by
    intro address below
    simpa only [InitialSource.reader,List.append_nil] using RepairedReader.ReadMemory.atom_bytes names address below
  intro symbol p q found
  exact RepairedReader.EvalMemory.original_raw_field (InitialSource.eval_memory world) bytes found

/-- Every finite ORIGINAL READ preserves atom-only defined fields by its
    actual frozen-map heap frame, through arbitrary nested lists. -/
theorem original_read_atoms {context : AssemblyReader.ReaderContext}
    {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyReader.Read context st out value events) (atoms : AtomFields st.eval) :
    AtomFields out.eval := by
  intro symbol p q found
  rw [(AssemblyReader.read_heap_frame source).2.2] at found
  exact atoms symbol p q found

/-- Atom-only fields hold after every finite READ from the actual original
    initialized reader; no chosen expression, refreshed map or future run is assumed. -/
theorem initialized_read_atoms {context : AssemblyReader.ReaderContext}
    {world : X86.BiosWorld} {out : AssemblyReader.ReaderState} {value : Ptr}
    {events : List X86.BiosEvent}
    (source : AssemblyReader.Read context (InitialSource.reader world) out value events) :
    AtomFields out.eval :=
  original_read_atoms source (initial_atom_fields world)

/-- Corrected record READ establishes atom-only partial fields without an
    initial map-equality or metadata-stability premise. -/
theorem record_read_atoms {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {arguments first environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat} {before after : SourceNames}
    (source : RecordNamedReadCost metadata st arguments first environment out result events cost before after) :
    AtomFields out := by
  obtain ⟨reader,final,boundary,initial,finish,old,new,read⟩:=source
  rw [←finish]
  obtain ⟨parsed,source,rfl⟩:=read
  intro symbol p q found
  change AssemblyReader.recordAtomicFields parsed.records symbol=some (p,q) at found
  rw [source_record_fields] at found
  obtain ⟨_,_,_,head,tail⟩:=(view_atomic_fields_iff _ _ _ _).mp found
  exact ⟨_,_,head,tail⟩
macro "partial_atom_branches" : tactic => `(tactic| (
  · intro st environment names initial;exact initial
  · intro lookupCost st symbol environment result names nonzero lookup initial;exact initial
  · intro st address arguments environment value rest names first second initial;exact initial
  · intro childCost st out address clauses environment result events before after first child ih
    exact ih
  · intro firstCost gcCost secondCost st st1 st2 address function arguments environment values result
      firstEvents secondEvents heap next root before middle after first notQuote notCond head tail gc ihHead ihTail initial
    exact ihTail (ihHead initial)
  · intro st environment names initial;exact initial
  · intro firstCost secondCost st st1 st2 arguments expression savedTail environment value values
      ev1 ev2 before middle after nonempty fetched first second ihFirst ihSecond initial
    exact ihSecond (ihFirst initial)
  · intro firstCost secondCost st st1 st2 clauses clause rest test payload environment predicate
      currentClause currentRest ignored bodyTail body bodyRest result ev1 ev2 before middle after
      clausesFields clauseFields first nonzero currentFields currentClauseFields bodyFields second ihFirst ihSecond initial
    exact ihSecond (ihFirst initial)
  · intro firstCost secondCost st st1 st2 clauses clause rest test payload environment ignored tail
      result ev1 ev2 before middle after clausesFields clauseFields first currentFields second ihFirst ihSecond initial
    exact ihSecond (ihFirst initial)
  · intro bindingCost childCost st st1 st2 address arguments environment tag functionTail parameters savedBodyTail
      ignored bodyTail body rest extended result events before after functionFields parameterFields binding
      currentFields bodyFields child ih initial
    exact ih initial
  · intro childCost lookupCost st out symbol arguments environment function result events before after
      dispatch lookup child ih
    exact ih
  · intro st symbol arguments environment p tail q rest names dispatch first second initial;exact initial
  · intro st symbol arguments environment p tail q rest names dispatch first second initial;exact initial
  · intro st symbol arguments environment p rest names dispatch first initial;exact initial
  · intro st symbol arguments environment p rest x y names dispatch first second initial;exact initial
  · intro st symbol arguments environment p rest x y names dispatch first second initial;exact initial
  · intro primitiveCost st out symbol arguments environment p rest result events before after
      dispatch fetched primitive initial
    exact record_read_atoms primitive
  · intro primitiveCost st out symbol arguments environment p rest result events before after
      dispatch fetched primitive initial
    obtain ⟨same,metadata,print⟩ := primitive
    have original := print_builtin_cost_erases browserPrintContext before.spelling print
    have frame := AssemblyPrinter.print_builtin_frame original
    intro symbol p q found
    rw [frame.2.1] at found
    exact initial symbol p q found

))

/-- Every record-named eval constructor retains atom-only defined fields.
    Corrected READ establishes this property; PRINT and both GC orders retain it. -/
theorem eval_atoms {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat} {before after : SourceNames}
    (source : RecordNamedEvalCost metadata st expression environment out result events cost before after) :
    AtomFields st → AtomFields out := by
  refine RecordNamedEvalCost.rec
    (motive_1:=fun st _ _ out _ _ _ _ _ _=>AtomFields st → AtomFields out)
    (motive_2:=fun st _ _ out _ _ _ _ _ _=>AtomFields st → AtomFields out)
    (motive_3:=fun st _ _ out _ _ _ _ _ _=>AtomFields st → AtomFields out)
    (motive_4:=fun st _ _ _ out _ _ _ _ _ _=>AtomFields st → AtomFields out)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  partial_atom_branches

/-- Every record-named evlis constructor retains atom-only defined fields.
    Corrected READ establishes this property; PRINT and both GC orders retain it. -/
theorem evlis_atoms {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {arguments environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat} {before after : SourceNames}
    (source : RecordNamedEvlisCost metadata st arguments environment out result events cost before after) :
    AtomFields st → AtomFields out := by
  refine RecordNamedEvlisCost.rec
    (motive_1:=fun st _ _ out _ _ _ _ _ _=>AtomFields st → AtomFields out)
    (motive_2:=fun st _ _ out _ _ _ _ _ _=>AtomFields st → AtomFields out)
    (motive_3:=fun st _ _ out _ _ _ _ _ _=>AtomFields st → AtomFields out)
    (motive_4:=fun st _ _ _ out _ _ _ _ _ _=>AtomFields st → AtomFields out)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  partial_atom_branches

/-- Every record-named evcon constructor retains atom-only defined fields.
    Corrected READ establishes this property; PRINT and both GC orders retain it. -/
theorem evcon_atoms {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {clauses environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat} {before after : SourceNames}
    (source : RecordNamedEvconCost metadata st clauses environment out result events cost before after) :
    AtomFields st → AtomFields out := by
  refine RecordNamedEvconCost.rec
    (motive_1:=fun st _ _ out _ _ _ _ _ _=>AtomFields st → AtomFields out)
    (motive_2:=fun st _ _ out _ _ _ _ _ _=>AtomFields st → AtomFields out)
    (motive_3:=fun st _ _ out _ _ _ _ _ _=>AtomFields st → AtomFields out)
    (motive_4:=fun st _ _ _ out _ _ _ _ _ _=>AtomFields st → AtomFields out)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  partial_atom_branches

/-- Every record-named apply constructor retains atom-only defined fields.
    Corrected READ establishes this property; PRINT and both GC orders retain it. -/
theorem apply_atoms {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {function arguments environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat} {before after : SourceNames}
    (source : RecordNamedApplyCost metadata st function arguments environment out result events cost before after) :
    AtomFields st → AtomFields out := by
  refine RecordNamedApplyCost.rec
    (motive_1:=fun st _ _ out _ _ _ _ _ _=>AtomFields st → AtomFields out)
    (motive_2:=fun st _ _ out _ _ _ _ _ _=>AtomFields st → AtomFields out)
    (motive_3:=fun st _ _ out _ _ _ _ _ _=>AtomFields st → AtomFields out)
    (motive_4:=fun st _ _ _ out _ _ _ _ _ _=>AtomFields st → AtomFields out)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  partial_atom_branches

/-- Atom-only source fields give the selected old duty at every GC mark. -/
theorem partial_fetch_old {st : AssemblyLisp.EvalState} {mark : Nat} {argument p q : Ptr}
    (atoms : AtomFields st) (found : AssemblyLisp.fetch st argument=some (p,q)) :
    FetchAtomicOld mark argument p q := by
  cases argument with
  | cell address => trivial
  | atom symbol =>
    obtain ⟨a,b,rfl,rfl⟩:=atoms symbol p q found
    exact ⟨True.intro,True.intro⟩

/-- Inclusion supplies the actual lifted selected fetch, while atom-only
    fields supply outside fixedness at every mark after either collection. -/
theorem partial_collected_fetch {st : AssemblyLisp.EvalState} {names : SourceNames}
    {mark next : Nat} {heap : Heap} {argument p q : Ptr}
    (included : PartialFieldLift.Included st names) (atoms : AtomFields st)
    (found : AssemblyLisp.fetch (AssemblyLisp.collect st heap next) argument=some (p,q)) :
    AssemblyLisp.fetch (AssemblyLisp.collect (FieldLift.state names st) heap next) argument=some (p,q) ∧
    FetchAtomicOutside mark next argument p q := by
  exact ⟨PartialFieldLift.fetch (st:=AssemblyLisp.collect st heap next) (names:=names) included found,
    fetch_atomic_old_outside (partial_fetch_old (st:=AssemblyLisp.collect st heap next) atoms found)⟩

/-- Actual native16/drop/EQ continuation from all18 record-named children:
    only defined-field inclusion and atom-only source fields are required.
    Every original PRINT alias and both mixed GC orders are retained.
    Metadata stability and actual GC-entry/runtime/resource duties remain
    explicit; full original primitive annotation is not claimed. -/
theorem partial_children_collect_then_eq
    {context : AssemblyReader.ReaderContext}
    {initial parsed : AssemblyReader.ReaderState} {readResult : Ptr} {readEvents : List X86.BiosEvent}
    (read : AssemblyReader.Read context initial parsed readResult readEvents)
    (valid : Lisp.Valid initial.eval.data)
    {metadata : PrimitiveSourceMetadata} {st st1 gcState : AssemblyLisp.EvalState}
    (dataEq : st.data=parsed.eval.data)

    {sourceArguments sourceFunction sourceEnvironment sourceValues resultPtr : Ptr}
    {firstEvents secondEvents : List X86.BiosEvent} {firstCost secondCost : Nat}
    {before middle after : SourceNames}
    (stable : FieldLift.StableMetadata metadata)
    (included : PartialFieldLift.Included st before)
    (atoms : AtomFields st)
    (head : RecordNamedEvlisCost metadata st sourceArguments sourceEnvironment st1 sourceValues
      firstEvents firstCost before middle)
    (sourceTail : RecordNamedApplyCost metadata st1 sourceFunction sourceValues sourceEnvironment gcState resultPtr
      secondEvents secondCost middle after)
    {env : RepairedReader.EvaluatorRuntime} {bounds : ScanBounds}
    (profile : RepairedReader.EvaluatorCopyProfile env) (maximum : profile.runtime.maxPages=bounds.maxPages)
    {ceiling : RepairedReader.EvaluationCeiling}
    {fuel cost sourceFuel : Nat} {copyResult : CopyResult}
    {steps pending hits : I32} {s : StoreRecord} {m : Memory} {caller : Frame}
    {w : HostWorld} {dynamic : List (Nat × List X86.Byte)}
    (inputs : RawRecordEvaluationInputs env bounds (FieldLift.state after gcState) [] (cost+1) ceiling after fuel
      steps pending hits s caller m w dynamic)
    (source : copy gcState.data.heap st.data.next sourceFuel gcState.data.heap gcState.data.next resultPtr=some copyResult)
    (costEq : cost=1+3*(copyResult.next-gcState.data.next)) (encoded : Encodable resultPtr)
    (capacity : copyResult.next≤ceiling.heap)
    {leftHeap : Heap} {leftNext : Nat} {leftRoot : Ptr}
    (left : C.HeapCollect st.data.next gcState.data.heap gcState.data.next resultPtr leftHeap leftNext leftRoot)
    (arguments rest first second tail environment : Ptr)
    (found : AssemblyLisp.fetch (AssemblyLisp.collect gcState leftHeap leftNext) arguments=some (first,rest))
    (secondFound : AssemblyLisp.fetch (AssemblyLisp.collect gcState leftHeap leftNext) rest=some (second,tail))
    (symbol : Nat) (kind : AssemblyLisp.builtinKind symbol=.eq)
    (b : HostBindings) (address : Nat) (binding : profile.runtime.inst.funcs[16]?=some address)
    (closure : profile.runtime.funcs[address]?=some
      (.funcNative profile.runtime.inst (.tf [.i32,.i32] [.i32]) [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body)) :
    let heap := C.compactHeap copyResult.heap st.data.next gcState.data.next (copyResult.next-gcState.data.next)
    let next := st.data.next+(copyResult.next-gcState.data.next)
    ∃ shape, ∃ leftPlan rightPlan : Plan shape,
      leftNext=st.data.next+shape.cells ∧ next=st.data.next+shape.cells ∧
      LaidOut st.data.next leftHeap st.data.next leftRoot leftPlan ∧
      LaidOut st.data.next heap st.data.next (mapPtr (C.renumber st.data.next gcState.data.next) copyResult.root) rightPlan ∧
      ∃ collectActions s' m' w' eqActions sequenceActions,
        BrowserRun b collectActions
          ⟨s,caller,[const32 (BitVec.ofNat 32 st.data.next),const32 (runtimeWord resultPtr),.basic (.call 16)],w⟩
          ⟨s',caller,[const32 (runtimeWord (mapPtr (C.renumber st.data.next gcState.data.next) copyResult.root))],w'⟩ ∧
        BrowserRun b eqActions
          ⟨s',caller,applyCall (.atom symbol) (mapPtr (relocate leftPlan rightPlan st.data.next) arguments)
            (mapPtr (relocate leftPlan rightPlan st.data.next) environment) caller,w'⟩
          ⟨scanTickStore env.toScanRuntime s' (fuel-cost) (steps+BitVec.ofNat 32 cost),caller,
            [const32 (runtimeWord (AssemblyLisp.eqResult first second))],hitWorld w' 11⟩ ∧
        BrowserRun b sequenceActions
          ⟨s,caller,[const32 (BitVec.ofNat 32 st.data.next),const32 (runtimeWord resultPtr),.basic (.call 16)] ++
            [.basic .drop] ++ applyCall (.atom symbol) (mapPtr (relocate leftPlan rightPlan st.data.next) arguments)
              (mapPtr (relocate leftPlan rightPlan st.data.next) environment) caller,w⟩
          ⟨scanTickStore env.toScanRuntime s' (fuel-cost) (steps+BitVec.ofNat 32 cost),caller,
            [const32 (runtimeWord (AssemblyLisp.eqResult first second))],hitWorld w' 11⟩ ∧
        RawRecordEvaluationState env bounds (AssemblyLisp.collect (FieldLift.state after gcState) heap next) after
          ((fuel-cost)-1) ((steps+BitVec.ofNat 32 cost)+1) pending hits
          (scanTickStore env.toScanRuntime s' (fuel-cost) (steps+BitVec.ofNat 32 cost)) m' dynamic ∧
        OldClosed heap next ∧ Encodable (AssemblyLisp.eqResult first second) ∧
        lengthMem m≤lengthMem m' ∧ EvaluationEffects w (hitWorld w' 11) [] := by
  obtain ⟨middleIncluded,rawHead⟩ := PartialFieldLift.evlis stable head included
  obtain ⟨afterIncluded,rawTail⟩ := PartialFieldLift.apply stable sourceTail middleIncluded
  have middleAtoms:=evlis_atoms head atoms
  have afterAtoms:=apply_atoms sourceTail middleAtoms
  obtain ⟨firstRaw,firstOutside⟩ := partial_collected_fetch (mark:=st.data.next) afterIncluded afterAtoms found
  obtain ⟨secondRaw,secondOutside⟩ := partial_collected_fetch (mark:=st.data.next) afterIncluded afterAtoms secondFound
  exact raw_read_application_collect_then_eq_selected (st:=FieldLift.state before st)
    (st1:=FieldLift.state middle st1) (gcState:=FieldLift.state after gcState)
    read valid dataEq rawHead rawTail
    profile maximum inputs source costEq encoded capacity left arguments rest first second tail environment
    firstRaw secondRaw firstOutside secondOutside symbol kind b address binding closure

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.initial_atom_fields
#print axioms SectorLisp.WasmBridge.RawGcBoundary.record_read_atoms
#print axioms SectorLisp.WasmBridge.RawGcBoundary.eval_atoms
#print axioms SectorLisp.WasmBridge.RawGcBoundary.evlis_atoms
#print axioms SectorLisp.WasmBridge.RawGcBoundary.evcon_atoms
#print axioms SectorLisp.WasmBridge.RawGcBoundary.apply_atoms
#print axioms SectorLisp.WasmBridge.RawGcBoundary.partial_fetch_old
#print axioms SectorLisp.WasmBridge.RawGcBoundary.partial_collected_fetch
#print axioms SectorLisp.WasmBridge.RawGcBoundary.partial_children_collect_then_eq
#print axioms SectorLisp.WasmBridge.RawGcBoundary.original_read_atoms
#print axioms SectorLisp.WasmBridge.RawGcBoundary.initialized_read_atoms

#print axioms SectorLisp.WasmBridge.RawGcBoundary.initial_field_inclusion
