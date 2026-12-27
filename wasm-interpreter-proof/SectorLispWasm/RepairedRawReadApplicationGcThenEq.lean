import SectorLispWasm.RepairedRawGcThenEq
import SectorLispWasm.RepairedRawSourceHeapFrame

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm

/-- Original READ and all18 source children derive collection order and
    prefix closure, then construct actual native16/drop/EQ with only the two
    selected atomic-fetch duties. No condition on unused raw fields is imposed.
    The actual Apply result/frontier/final names and complete returned runtime,
    effects and both original GC orders are retained. GC-entry runtime/resources
    and selected atomic decoded pointers remain explicit; the full initialized
    recursive correspondence and host theorem remain open. -/
theorem raw_read_application_collect_then_eq_selected
    {context : AssemblyReader.ReaderContext}
    {initial parsed : AssemblyReader.ReaderState} {readResult : Ptr} {readEvents : List X86.BiosEvent}
    (read : AssemblyReader.Read context initial parsed readResult readEvents)
    (valid : Lisp.Valid initial.eval.data)
    {metadata : PrimitiveSourceMetadata} {st st1 gcState : AssemblyLisp.EvalState}
    (dataEq : st.data=parsed.eval.data)
    {sourceArguments sourceFunction sourceEnvironment sourceValues resultPtr : Ptr}
    {firstEvents secondEvents : List X86.BiosEvent} {firstCost secondCost : Nat}
    {before middle after : SourceNames}
    (head : RawRecordNamedEvlisCost metadata st sourceArguments sourceEnvironment st1 sourceValues
      firstEvents firstCost before middle)
    (sourceTail : RawRecordNamedApplyCost metadata st1 sourceFunction sourceValues sourceEnvironment gcState resultPtr
      secondEvents secondCost middle after)
    {env : RepairedReader.EvaluatorRuntime} {bounds : ScanBounds}
    (profile : RepairedReader.EvaluatorCopyProfile env) (maximum : profile.runtime.maxPages=bounds.maxPages)
    {ceiling : RepairedReader.EvaluationCeiling}
    {fuel cost sourceFuel : Nat} {copyResult : CopyResult}
    {steps pending hits : I32} {s : StoreRecord} {m : Memory} {caller : Frame}
    {w : HostWorld} {dynamic : List (Nat × List X86.Byte)}
    (inputs : RawRecordEvaluationInputs env bounds gcState [] (cost+1) ceiling after fuel
      steps pending hits s caller m w dynamic)
    (source : copy gcState.data.heap st.data.next sourceFuel gcState.data.heap gcState.data.next resultPtr=some copyResult)
    (costEq : cost=1+3*(copyResult.next-gcState.data.next)) (encoded : Encodable resultPtr)
    (capacity : copyResult.next≤ceiling.heap)
    {leftHeap : Heap} {leftNext : Nat} {leftRoot : Ptr}
    (left : C.HeapCollect st.data.next gcState.data.heap gcState.data.next resultPtr leftHeap leftNext leftRoot)
    (arguments rest first second tail environment : Ptr)
    (found : AssemblyLisp.fetch (AssemblyLisp.collect gcState leftHeap leftNext) arguments=some (first,rest))
    (secondFound : AssemblyLisp.fetch (AssemblyLisp.collect gcState leftHeap leftNext) rest=some (second,tail))
    (firstAtomic : FetchAtomicOutside st.data.next leftNext arguments first rest)
    (secondAtomic : FetchAtomicOutside st.data.next leftNext rest second tail)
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
        RawRecordEvaluationState env bounds (AssemblyLisp.collect gcState heap next) after
          ((fuel-cost)-1) ((steps+BitVec.ofNat 32 cost)+1) pending hits
          (scanTickStore env.toScanRuntime s' (fuel-cost) (steps+BitVec.ofNat 32 cost)) m' dynamic ∧
        OldClosed heap next ∧ Encodable (AssemblyLisp.eqResult first second) ∧
        lengthMem m≤lengthMem m' ∧ EvaluationEffects w (hitWorld w' 11) [] := by
  have kept := Lisp.keeps_trans (raw_evlis_keeps head) (raw_apply_keeps sourceTail)
  have parentClosed : OldClosed st.data.heap st.data.next := by
    rw [dataEq]
    exact read_heap_closed read valid parsed.eval.data.next
  have closed : OldClosed gcState.data.heap st.data.next := by
    intro address p q old found
    have original : st.data.heap address=some (p,q) := (kept.2 address old).symm.trans found
    exact parentClosed address p q old original
  exact raw_collect_then_eq_selected profile maximum inputs source costEq encoded kept.1 capacity closed
    left arguments rest first second tail environment found secondFound firstAtomic secondAtomic symbol kind b address binding closure

/-- Compatibility result under the earlier global atomic duty. -/
theorem raw_read_application_collect_then_eq
    {context : AssemblyReader.ReaderContext}
    {initial parsed : AssemblyReader.ReaderState} {readResult : Ptr} {readEvents : List X86.BiosEvent}
    (read : AssemblyReader.Read context initial parsed readResult readEvents)
    (valid : Lisp.Valid initial.eval.data)
    {metadata : PrimitiveSourceMetadata} {st st1 gcState : AssemblyLisp.EvalState}
    (dataEq : st.data=parsed.eval.data)
    {sourceArguments sourceFunction sourceEnvironment sourceValues resultPtr : Ptr}
    {firstEvents secondEvents : List X86.BiosEvent} {firstCost secondCost : Nat}
    {before middle after : SourceNames}
    (head : RawRecordNamedEvlisCost metadata st sourceArguments sourceEnvironment st1 sourceValues
      firstEvents firstCost before middle)
    (sourceTail : RawRecordNamedApplyCost metadata st1 sourceFunction sourceValues sourceEnvironment gcState resultPtr
      secondEvents secondCost middle after)
    {env : RepairedReader.EvaluatorRuntime} {bounds : ScanBounds}
    (profile : RepairedReader.EvaluatorCopyProfile env) (maximum : profile.runtime.maxPages=bounds.maxPages)
    {ceiling : RepairedReader.EvaluationCeiling}
    {fuel cost sourceFuel : Nat} {copyResult : CopyResult}
    {steps pending hits : I32} {s : StoreRecord} {m : Memory} {caller : Frame}
    {w : HostWorld} {dynamic : List (Nat × List X86.Byte)}
    (inputs : RawRecordEvaluationInputs env bounds gcState [] (cost+1) ceiling after fuel
      steps pending hits s caller m w dynamic)
    (source : copy gcState.data.heap st.data.next sourceFuel gcState.data.heap gcState.data.next resultPtr=some copyResult)
    (costEq : cost=1+3*(copyResult.next-gcState.data.next)) (encoded : Encodable resultPtr)
    (capacity : copyResult.next≤ceiling.heap)
    (atomic : AtomicFieldsOld st.data.next gcState)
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
        RawRecordEvaluationState env bounds (AssemblyLisp.collect gcState heap next) after
          ((fuel-cost)-1) ((steps+BitVec.ofNat 32 cost)+1) pending hits
          (scanTickStore env.toScanRuntime s' (fuel-cost) (steps+BitVec.ofNat 32 cost)) m' dynamic ∧
        OldClosed heap next ∧ Encodable (AssemblyLisp.eqResult first second) ∧
        lengthMem m≤lengthMem m' ∧ EvaluationEffects w (hitWorld w' 11) [] := by
  exact raw_read_application_collect_then_eq_selected read valid dataEq head sourceTail profile maximum
    inputs source costEq encoded capacity left arguments rest first second tail environment found secondFound
    (fetch_atomic_old_outside (atomic_fields_old_selected atomic found)) (fetch_atomic_old_outside (atomic_fields_old_selected atomic secondFound))
    symbol kind b address binding closure

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.raw_read_application_collect_then_eq

#print axioms SectorLisp.WasmBridge.RawGcBoundary.raw_read_application_collect_then_eq_selected
