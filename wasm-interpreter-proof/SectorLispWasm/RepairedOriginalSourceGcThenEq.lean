import SectorLispWasm.RepairedRecordRecursiveFieldLift
import SectorLispWasm.RepairedRawReadApplicationGcThenEq

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm

/-- A defined ORIGINAL partial atomic fetch contains atoms, so its selected
    pair is old at every GC mark. Cells require no atomic-field duty. -/
theorem original_fetch_old {st : AssemblyLisp.EvalState} {names : SourceNames}
    {mark : Nat} {argument p q : Ptr}
    (coherent : st.atomicFields=AssemblyReader.recordAtomicFields names.records)
    (found : AssemblyLisp.fetch st argument=some (p,q)) : FetchAtomicOld mark argument p q := by
  cases argument with
  | cell address => trivial
  | atom symbol =>
    change st.atomicFields symbol=some (p,q) at found
    rw [coherent,source_record_fields] at found
    obtain ⟨_,_,_,rfl,rfl⟩ := (view_atomic_fields_iff _ _ _ _).mp found
    exact ⟨True.intro,True.intro⟩

/-- The actual ORIGINAL selected fetch yields both its lifted raw fetch and
    outside-interval duty, including after original collection. No numeric
    word bound, target fetch or arbitrary global raw-field condition is given. -/
theorem original_collected_fetch {st : AssemblyLisp.EvalState} {names : SourceNames}
    {mark next : Nat} {heap : Heap} {argument p q : Ptr}
    (coherent : st.atomicFields=AssemblyReader.recordAtomicFields names.records)
    (found : AssemblyLisp.fetch (AssemblyLisp.collect st heap next) argument=some (p,q)) :
    AssemblyLisp.fetch (AssemblyLisp.collect (FieldLift.state names st) heap next) argument=some (p,q) ∧
    FetchAtomicOutside mark next argument p q := by
  exact ⟨FieldLift.fetch (st:=AssemblyLisp.collect st heap next) (names:=names) coherent found,
    fetch_atomic_old_outside (original_fetch_old (st:=AssemblyLisp.collect st heap next) (names:=names) coherent found)⟩

/-- All18 record-named partial-field application children yield their raw children and
    final partial coherence. Actual original selected EQ fetches then derive
    raw fetches and atomic duties. The complete native16/drop/EQ run follows
    either original mixed-GC outcome, preserving exact state, result and events.
    GC-entry raw runtime, resources, metadata stability and initial partial
    coherence remain explicit; universal initialization/PRINT/host scope is open. -/
theorem record_children_collect_then_eq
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
    (coherent : st.atomicFields=AssemblyReader.recordAtomicFields before.records)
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
  obtain ⟨middleCoherent,rawHead⟩ := FieldLift.evlis stable head coherent
  obtain ⟨afterCoherent,rawTail⟩ := FieldLift.apply stable sourceTail middleCoherent
  obtain ⟨firstRaw,firstOutside⟩ := original_collected_fetch (mark:=st.data.next) afterCoherent found
  obtain ⟨secondRaw,secondOutside⟩ := original_collected_fetch (mark:=st.data.next) afterCoherent secondFound
  exact raw_read_application_collect_then_eq_selected (st:=FieldLift.state before st)
    (st1:=FieldLift.state middle st1) (gcState:=FieldLift.state after gcState)
    read valid dataEq rawHead rawTail
    profile maximum inputs source costEq encoded capacity left arguments rest first second tail environment
    firstRaw secondRaw firstOutside secondOutside symbol kind b address binding closure

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.original_fetch_old
#print axioms SectorLisp.WasmBridge.RawGcBoundary.original_collected_fetch
#print axioms SectorLisp.WasmBridge.RawGcBoundary.record_children_collect_then_eq
