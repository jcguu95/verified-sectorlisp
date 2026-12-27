import SectorLispWasm.RepairedRawGcAtomicEqExecution
import SectorLispWasm.RepairedRawGcClosure
import SectorLispWasm.RepairedRawFiniteCollectorSimulation

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm

/-- Construct actual native16/drop/EQ with atomic duties only for its two
    selected operand fetches. Unused raw fields impose no condition, and cell
    operands need no atomic duty. Both GC outcomes, the exact returned runtime,
    full concatenated execution, closure, typed EQ and effects are retained. -/
theorem raw_collect_then_eq_selected
    {env : RepairedReader.EvaluatorRuntime} {bounds : ScanBounds}
    (profile : RepairedReader.EvaluatorCopyProfile env) (maximum : profile.runtime.maxPages=bounds.maxPages)
    {st : AssemblyLisp.EvalState} {names : SourceNames} {ceiling : RepairedReader.EvaluationCeiling}
    {fuel cost mark sourceFuel : Nat} {pointer : Ptr} {result : CopyResult}
    {steps pending hits : I32} {s : StoreRecord} {m : Memory} {caller : Frame}
    {w : HostWorld} {dynamic : List (Nat × List X86.Byte)}
    (inputs : RawRecordEvaluationInputs env bounds st [] (cost+1) ceiling names fuel
      steps pending hits s caller m w dynamic)
    (source : copy st.data.heap mark sourceFuel st.data.heap st.data.next pointer=some result)
    (costEq : cost=1+3*(result.next-st.data.next)) (encoded : Encodable pointer)
    (order : mark≤st.data.next) (capacity : result.next≤ceiling.heap)
    (closed : OldClosed st.data.heap mark)
    {leftHeap : Heap} {leftNext : Nat} {leftRoot : Ptr}
    (left : C.HeapCollect mark st.data.heap st.data.next pointer leftHeap leftNext leftRoot)
    (arguments rest first second tail environment : Ptr)
    (found : AssemblyLisp.fetch (AssemblyLisp.collect st leftHeap leftNext) arguments=some (first,rest))
    (secondFound : AssemblyLisp.fetch (AssemblyLisp.collect st leftHeap leftNext) rest=some (second,tail))
    (firstAtomic : FetchAtomicOutside mark leftNext arguments first rest)
    (secondAtomic : FetchAtomicOutside mark leftNext rest second tail)
    (symbol : Nat) (kind : AssemblyLisp.builtinKind symbol=.eq)
    (b : HostBindings) (address : Nat) (binding : profile.runtime.inst.funcs[16]?=some address)
    (closure : profile.runtime.funcs[address]?=some
      (.funcNative profile.runtime.inst (.tf [.i32,.i32] [.i32]) [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body)) :
    let heap := C.compactHeap result.heap mark st.data.next (result.next-st.data.next)
    let next := mark+(result.next-st.data.next)
    ∃ shape, ∃ leftPlan rightPlan : Plan shape,
      leftNext=mark+shape.cells ∧ next=mark+shape.cells ∧
      LaidOut mark leftHeap mark leftRoot leftPlan ∧
      LaidOut mark heap mark (mapPtr (C.renumber mark st.data.next) result.root) rightPlan ∧
      ∃ collectActions s' m' w' eqActions sequenceActions,
        BrowserRun b collectActions
          ⟨s,caller,[const32 (BitVec.ofNat 32 mark),const32 (runtimeWord pointer),.basic (.call 16)],w⟩
          ⟨s',caller,[const32 (runtimeWord (mapPtr (C.renumber mark st.data.next) result.root))],w'⟩ ∧
        BrowserRun b eqActions
          ⟨s',caller,applyCall (.atom symbol) (mapPtr (relocate leftPlan rightPlan mark) arguments)
            (mapPtr (relocate leftPlan rightPlan mark) environment) caller,w'⟩
          ⟨scanTickStore env.toScanRuntime s' (fuel-cost) (steps+BitVec.ofNat 32 cost),caller,
            [const32 (runtimeWord (AssemblyLisp.eqResult first second))],hitWorld w' 11⟩ ∧
        BrowserRun b sequenceActions
          ⟨s,caller,[const32 (BitVec.ofNat 32 mark),const32 (runtimeWord pointer),.basic (.call 16)] ++
            [.basic .drop] ++ applyCall (.atom symbol) (mapPtr (relocate leftPlan rightPlan mark) arguments)
              (mapPtr (relocate leftPlan rightPlan mark) environment) caller,w⟩
          ⟨scanTickStore env.toScanRuntime s' (fuel-cost) (steps+BitVec.ofNat 32 cost),caller,
            [const32 (runtimeWord (AssemblyLisp.eqResult first second))],hitWorld w' 11⟩ ∧
        RawRecordEvaluationState env bounds (AssemblyLisp.collect st heap next) names
          ((fuel-cost)-1) ((steps+BitVec.ofNat 32 cost)+1) pending hits
          (scanTickStore env.toScanRuntime s' (fuel-cost) (steps+BitVec.ofNat 32 cost)) m' dynamic ∧
        OldClosed heap next ∧ Encodable (AssemblyLisp.eqResult first second) ∧
        lengthMem m≤lengthMem m' ∧ EvaluationEffects w (hitWorld w' 11) [] := by
  dsimp only
  have collectInputs : RawRecordEvaluationInputs env bounds st [] cost ceiling names fuel
      steps pending hits s caller m w dynamic :=
    {inputs with enough := by have enough:=inputs.enough;omega}
  obtain ⟨collectActions,s',m',w',collectRun,state,rootEncoded,growth,effects,input'⟩ :=
    raw_finite_collect_simulation profile maximum collectInputs source costEq encoded order capacity b address binding closure
  have right : C.HeapCollect mark st.data.heap st.data.next pointer
      (C.compactHeap result.heap mark st.data.next (result.next-st.data.next))
      (mark+(result.next-st.data.next)) (mapPtr (C.renumber mark st.data.next) result.root) :=
    .run (copy_logical_car_first source)
  have positive : 0<fuel-cost := by have enough:=inputs.enough;omega
  obtain ⟨shape,leftPlan,rightPlan,leftCount,rightCount,leftLayout,rightLayout,
      eqActions,eqRun,post,eqEncoded,eqEffects⟩ :=
    raw_eq_after_mixed_gc_selected st.data.heap leftHeap _ mark st.data.next leftNext _ pointer leftRoot _
      left right order closed st arguments rest first second tail environment found secondFound
      env bounds firstAtomic secondAtomic names (fuel-cost) (steps+BitVec.ofNat 32 cost) pending hits s' m' caller b w' dynamic
      symbol state positive inputs.instanceEq kind
  let eqCode := applyCall (.atom symbol) (mapPtr (relocate leftPlan rightPlan mark) arguments)
    (mapPtr (relocate leftPlan rightPlan mark) environment) caller
  let suffix := [.basic .drop] ++ eqCode
  have collectRest : BrowserRun b collectActions
      ⟨s,caller,[const32 (BitVec.ofNat 32 mark),const32 (runtimeWord pointer),.basic (.call 16)] ++ suffix,w⟩
      ⟨s',caller,[const32 (runtimeWord (mapPtr (C.renumber mark st.data.next) result.root)),.basic .drop] ++ eqCode,w'⟩ := by
    simpa [appendBrowserConfig,suffix] using
      browser_run_append collectRun suffix
  have dropped : ReduceTrans
      (s',caller,[const32 (runtimeWord (mapPtr (C.renumber mark st.data.next) result.root)),.basic .drop])
      (s',caller,[]) := .tail .refl (.simple (.drop))
  obtain ⟨dropActions,dropRun,_⟩ := browser_run_of_reduceTrans (reduceTrans_append dropped eqCode) b w'
  have dropEq := browser_run_trans (by simpa only [List.nil_append] using dropRun) eqRun
  have sequence := browser_run_trans collectRest dropEq
  exact ⟨shape,leftPlan,rightPlan,leftCount,rightCount,leftLayout,rightLayout,
    collectActions,s',m',w',eqActions,_,collectRun,eqRun,by simpa only [suffix,List.append_assoc] using sequence,post,
    heap_collect_closed right order closed,eqEncoded,growth,by simpa using effects.trans eqEffects⟩

/-- Compatibility result under the earlier global atomic duty. -/
theorem raw_collect_then_eq
    {env : RepairedReader.EvaluatorRuntime} {bounds : ScanBounds}
    (profile : RepairedReader.EvaluatorCopyProfile env) (maximum : profile.runtime.maxPages=bounds.maxPages)
    {st : AssemblyLisp.EvalState} {names : SourceNames} {ceiling : RepairedReader.EvaluationCeiling}
    {fuel cost mark sourceFuel : Nat} {pointer : Ptr} {result : CopyResult}
    {steps pending hits : I32} {s : StoreRecord} {m : Memory} {caller : Frame}
    {w : HostWorld} {dynamic : List (Nat × List X86.Byte)}
    (inputs : RawRecordEvaluationInputs env bounds st [] (cost+1) ceiling names fuel
      steps pending hits s caller m w dynamic)
    (source : copy st.data.heap mark sourceFuel st.data.heap st.data.next pointer=some result)
    (costEq : cost=1+3*(result.next-st.data.next)) (encoded : Encodable pointer)
    (order : mark≤st.data.next) (capacity : result.next≤ceiling.heap)
    (closed : OldClosed st.data.heap mark) (atomic : AtomicFieldsOld mark st)
    {leftHeap : Heap} {leftNext : Nat} {leftRoot : Ptr}
    (left : C.HeapCollect mark st.data.heap st.data.next pointer leftHeap leftNext leftRoot)
    (arguments rest first second tail environment : Ptr)
    (found : AssemblyLisp.fetch (AssemblyLisp.collect st leftHeap leftNext) arguments=some (first,rest))
    (secondFound : AssemblyLisp.fetch (AssemblyLisp.collect st leftHeap leftNext) rest=some (second,tail))
    (symbol : Nat) (kind : AssemblyLisp.builtinKind symbol=.eq)
    (b : HostBindings) (address : Nat) (binding : profile.runtime.inst.funcs[16]?=some address)
    (closure : profile.runtime.funcs[address]?=some
      (.funcNative profile.runtime.inst (.tf [.i32,.i32] [.i32]) [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body)) :
    let heap := C.compactHeap result.heap mark st.data.next (result.next-st.data.next)
    let next := mark+(result.next-st.data.next)
    ∃ shape, ∃ leftPlan rightPlan : Plan shape,
      leftNext=mark+shape.cells ∧ next=mark+shape.cells ∧
      LaidOut mark leftHeap mark leftRoot leftPlan ∧
      LaidOut mark heap mark (mapPtr (C.renumber mark st.data.next) result.root) rightPlan ∧
      ∃ collectActions s' m' w' eqActions sequenceActions,
        BrowserRun b collectActions
          ⟨s,caller,[const32 (BitVec.ofNat 32 mark),const32 (runtimeWord pointer),.basic (.call 16)],w⟩
          ⟨s',caller,[const32 (runtimeWord (mapPtr (C.renumber mark st.data.next) result.root))],w'⟩ ∧
        BrowserRun b eqActions
          ⟨s',caller,applyCall (.atom symbol) (mapPtr (relocate leftPlan rightPlan mark) arguments)
            (mapPtr (relocate leftPlan rightPlan mark) environment) caller,w'⟩
          ⟨scanTickStore env.toScanRuntime s' (fuel-cost) (steps+BitVec.ofNat 32 cost),caller,
            [const32 (runtimeWord (AssemblyLisp.eqResult first second))],hitWorld w' 11⟩ ∧
        BrowserRun b sequenceActions
          ⟨s,caller,[const32 (BitVec.ofNat 32 mark),const32 (runtimeWord pointer),.basic (.call 16)] ++
            [.basic .drop] ++ applyCall (.atom symbol) (mapPtr (relocate leftPlan rightPlan mark) arguments)
              (mapPtr (relocate leftPlan rightPlan mark) environment) caller,w⟩
          ⟨scanTickStore env.toScanRuntime s' (fuel-cost) (steps+BitVec.ofNat 32 cost),caller,
            [const32 (runtimeWord (AssemblyLisp.eqResult first second))],hitWorld w' 11⟩ ∧
        RawRecordEvaluationState env bounds (AssemblyLisp.collect st heap next) names
          ((fuel-cost)-1) ((steps+BitVec.ofNat 32 cost)+1) pending hits
          (scanTickStore env.toScanRuntime s' (fuel-cost) (steps+BitVec.ofNat 32 cost)) m' dynamic ∧
        OldClosed heap next ∧ Encodable (AssemblyLisp.eqResult first second) ∧
        lengthMem m≤lengthMem m' ∧ EvaluationEffects w (hitWorld w' 11) [] := by
  exact raw_collect_then_eq_selected profile maximum inputs source costEq encoded order capacity closed
    left arguments rest first second tail environment found secondFound
    (fetch_atomic_old_outside (atomic_fields_old_selected atomic found)) (fetch_atomic_old_outside (atomic_fields_old_selected atomic secondFound))
    symbol kind b address binding closure

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.raw_collect_then_eq

#print axioms SectorLisp.WasmBridge.RawGcBoundary.raw_collect_then_eq_selected
