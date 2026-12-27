import SectorLispWasm.RepairedRawGcHalfwordBoundary
import SectorLispWasm.RepairedRawGcSelectedPrimitives
import SectorLispWasm.RepairedRawGcAllocationContinuation
import SectorLispWasm.RepairedRawReadApplicationGcThenEq

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm

/-- Complete actual EQ after either original mixed-GC outcome.
    The existing common raw state and actual mark≥8192 discharge every selected
    atomic-fetch duty; no separate field-oldness or numeric-load premise remains.
    All source fetches, original mixed-order outcomes, complete returned runtime,
    resources and ordered host effects are retained. Smaller marks and full
    original metadata/alias/recursive/host correspondence remain open. -/
theorem raw_eq_after_mixed_gc_halfword
    (src leftHeap rightHeap : Heap) (mark base leftNext rightNext : Nat)
    (pointer leftRoot rightRoot : Ptr)
    (left : C.HeapCollect mark src base pointer leftHeap leftNext leftRoot)
    (right : C.HeapCollect mark src base pointer rightHeap rightNext rightRoot)
    (order : mark≤base) (closed : OldClosed src mark)
    (st : AssemblyLisp.EvalState) (arguments rest first second tail environment : Ptr)
    (found : AssemblyLisp.fetch (AssemblyLisp.collect st leftHeap leftNext) arguments=some (first,rest))
    (secondFound : AssemblyLisp.fetch (AssemblyLisp.collect st leftHeap leftNext) rest=some (second,tail))
    (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds)
    (names : SourceNames) (fuel : Nat) (steps pending hits : I32)
    (s : StoreRecord) (m : Memory) (caller : Frame) (b : HostBindings) (w : HostWorld)
    (dynamic : List (Nat × List X86.Byte)) (symbol : Nat)
    (state : RawRecordEvaluationState env bounds (AssemblyLisp.collect st rightHeap rightNext)
      names fuel steps pending hits s m dynamic)
    (large : 8192≤mark)
    (positive : 0<fuel) (instanceEq : caller.inst=env.inst)
    (kind : AssemblyLisp.builtinKind symbol=.eq) :
    ∃ shape, ∃ leftPlan rightPlan : Plan shape,
      leftNext=mark+shape.cells ∧ rightNext=mark+shape.cells ∧
      LaidOut mark leftHeap mark leftRoot leftPlan ∧
      LaidOut mark rightHeap mark rightRoot rightPlan ∧
      ∃ actions, BrowserRun b actions
        ⟨s,caller,applyCall (.atom symbol)
          (mapPtr (relocate leftPlan rightPlan mark) arguments)
          (mapPtr (relocate leftPlan rightPlan mark) environment) caller,w⟩
        ⟨scanTickStore env.toScanRuntime s fuel steps,caller,
          [const32 (runtimeWord (AssemblyLisp.eqResult first second))],hitWorld w 11⟩ ∧
      RawRecordEvaluationState env bounds (AssemblyLisp.collect st rightHeap rightNext)
        names (fuel-1) (steps+1) pending hits (scanTickStore env.toScanRuntime s fuel steps) m dynamic ∧
      Encodable (AssemblyLisp.eqResult first second) ∧ EvaluationEffects w (hitWorld w 11) [] := by
  have firstAtomic := raw_record_state_selected_outside (next:=leftNext) state large found
  have secondAtomic := raw_record_state_selected_outside (next:=leftNext) state large secondFound
  exact raw_eq_after_mixed_gc_selected src leftHeap rightHeap mark base leftNext rightNext
    pointer leftRoot rightRoot left right order closed st arguments rest first second tail environment
    found secondFound env bounds firstAtomic secondAtomic names fuel steps pending hits s m caller b w dynamic symbol
    state positive instanceEq kind

/-- Complete actual CAR/CDR after either original mixed-GC outcome.
    The existing common raw state and actual mark≥8192 discharge every selected
    atomic-fetch duty; no separate field-oldness or numeric-load premise remains.
    All source fetches, original mixed-order outcomes, complete returned runtime,
    resources and ordered host effects are retained. Smaller marks and full
    original metadata/alias/recursive/host correspondence remain open. -/
theorem raw_projection_after_mixed_gc_halfword
    (src leftHeap rightHeap : Heap) (mark base leftNext rightNext : Nat)
    (pointer leftRoot rightRoot : Ptr)
    (left : C.HeapCollect mark src base pointer leftHeap leftNext leftRoot)
    (right : C.HeapCollect mark src base pointer rightHeap rightNext rightRoot)
    (order : mark≤base) (closed : OldClosed src mark)
    (st : AssemblyLisp.EvalState) (arguments rest first head tail environment : Ptr)
    (found : AssemblyLisp.fetch (AssemblyLisp.collect st leftHeap leftNext) arguments=some (first,rest))
    (field : AssemblyLisp.fetch (AssemblyLisp.collect st leftHeap leftNext) first=some (head,tail))
    (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds)
    (names : SourceNames) (fuel : Nat) (steps pending hits : I32)
    (s : StoreRecord) (m : Memory) (caller : Frame) (b : HostBindings) (w : HostWorld)
    (dynamic : List (Nat × List X86.Byte)) (symbol : Nat)
    (state : RawRecordEvaluationState env bounds (AssemblyLisp.collect st rightHeap rightNext)
      names fuel steps pending hits s m dynamic)
    (large : 8192≤mark)
    (positive : 0<fuel) (instanceEq : caller.inst=env.inst)
    (takeCar : Bool) (kind : AssemblyLisp.builtinKind symbol=(if takeCar then .car else .cdr)) :
    ∃ shape, ∃ leftPlan rightPlan : Plan shape,
      leftNext=mark+shape.cells ∧ rightNext=mark+shape.cells ∧
      LaidOut mark leftHeap mark leftRoot leftPlan ∧
      LaidOut mark rightHeap mark rightRoot rightPlan ∧
      ∃ actions, BrowserRun b actions
        ⟨s,caller,applyCall (.atom symbol)
          (mapPtr (relocate leftPlan rightPlan mark) arguments)
          (mapPtr (relocate leftPlan rightPlan mark) environment) caller,w⟩
        ⟨scanTickStore env.toScanRuntime s fuel steps,caller,
          [const32 (runtimeWord (mapPtr (relocate leftPlan rightPlan mark) (if takeCar then head else tail)))],hitWorld w (if takeCar then 14 else 15)⟩ ∧
      RawRecordEvaluationState env bounds (AssemblyLisp.collect st rightHeap rightNext)
        names (fuel-1) (steps+1) pending hits (scanTickStore env.toScanRuntime s fuel steps) m dynamic ∧
      Encodable (mapPtr (relocate leftPlan rightPlan mark) (if takeCar then head else tail)) ∧ EvaluationEffects w (hitWorld w (if takeCar then 14 else 15)) [] := by
  have firstAtomic := raw_record_state_selected_outside (next:=leftNext) state large found
  have fieldAtomic := raw_record_state_selected_outside (next:=leftNext) state large field
  exact raw_projection_after_mixed_gc_selected src leftHeap rightHeap mark base leftNext rightNext
    pointer leftRoot rightRoot left right order closed st arguments rest first head tail environment
    found field env bounds firstAtomic fieldAtomic names fuel steps pending hits s m caller b w dynamic symbol
    state positive instanceEq takeCar kind

/-- Complete actual CONS after either original mixed-GC outcome.
    The existing common raw state and actual mark≥8192 discharge every selected
    atomic-fetch duty; no separate field-oldness or numeric-load premise remains.
    All source fetches, original mixed-order outcomes, complete returned runtime,
    resources and ordered host effects are retained. Smaller marks and full
    original metadata/alias/recursive/host correspondence remain open. -/
theorem raw_cons_after_mixed_gc_halfword
    (src leftHeap rightHeap : Heap) (mark base leftNext rightNext : Nat)
    (pointer leftRoot rightRoot : Ptr)
    (left : C.HeapCollect mark src base pointer leftHeap leftNext leftRoot)
    (right : C.HeapCollect mark src base pointer rightHeap rightNext rightRoot)
    (order : mark≤base) (closed : OldClosed src mark)
    (st : AssemblyLisp.EvalState) (arguments rest first second tail environment : Ptr)
    (found : AssemblyLisp.fetch (AssemblyLisp.collect st leftHeap leftNext) arguments=some (first,rest))
    (secondFound : AssemblyLisp.fetch (AssemblyLisp.collect st leftHeap leftNext) rest=some (second,tail))
    (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds)
    (names : SourceNames) (fuel : Nat) (steps pending hits : I32)
    (s : StoreRecord) (m : Memory) (caller : Frame) (b : HostBindings) (w : HostWorld)
    (dynamic : List (Nat × List X86.Byte)) (symbol : Nat)
    (state : RawRecordEvaluationState env bounds (AssemblyLisp.collect st rightHeap rightNext)
      names fuel steps pending hits s m dynamic)
    (large : 8192≤mark)
    (enough : 2≤fuel) (room : rightNext<env.heapLimit)
    (layout : cellAddress env.heapLimit≤bounds.scratch) (instanceEq : caller.inst=env.inst)
    (kind : AssemblyLisp.builtinKind symbol=.cons) :
    ∃ shape, ∃ leftPlan rightPlan : Plan shape,
      leftNext=mark+shape.cells ∧ rightNext=mark+shape.cells ∧
      LaidOut mark leftHeap mark leftRoot leftPlan ∧ LaidOut mark rightHeap mark rightRoot rightPlan ∧
      (∀ address p q, write leftHeap leftNext (first,second) address=some (p,q) ↔
        write rightHeap rightNext (mapPtr (relocate leftPlan rightPlan mark) first,
          mapPtr (relocate leftPlan rightPlan mark) second) (relocate leftPlan rightPlan mark address)=
          some (mapPtr (relocate leftPlan rightPlan mark) p,mapPtr (relocate leftPlan rightPlan mark) q)) ∧
      ∃ actions s', BrowserRun b actions
        ⟨s,caller,applyCall (.atom symbol) (mapPtr (relocate leftPlan rightPlan mark) arguments)
          (mapPtr (relocate leftPlan rightPlan mark) environment) caller,w⟩
        ⟨s',caller,[const32 (runtimeWord (mapPtr (relocate leftPlan rightPlan mark) (.cell leftNext)))],hitWorld w 12⟩ ∧
      RawRecordEvaluationState env bounds
        (AssemblyLisp.alloc (AssemblyLisp.collect st rightHeap rightNext)
          (mapPtr (relocate leftPlan rightPlan mark) first) (mapPtr (relocate leftPlan rightPlan mark) second))
        names (fuel-2) (steps+2) pending hits s'
        (cellMemory (ensuredMemory m (allocEnd rightNext)) rightNext
          (mapPtr (relocate leftPlan rightPlan mark) first) (mapPtr (relocate leftPlan rightPlan mark) second)) dynamic ∧
      lengthMem m≤lengthMem (cellMemory (ensuredMemory m (allocEnd rightNext)) rightNext
        (mapPtr (relocate leftPlan rightPlan mark) first) (mapPtr (relocate leftPlan rightPlan mark) second)) ∧
      Encodable (mapPtr (relocate leftPlan rightPlan mark) (.cell leftNext)) ∧ EvaluationEffects w (hitWorld w 12) [] := by
  have firstAtomic := raw_record_state_selected_outside (next:=leftNext) state large found
  have secondAtomic := raw_record_state_selected_outside (next:=leftNext) state large secondFound
  exact raw_cons_after_mixed_gc_selected src leftHeap rightHeap mark base leftNext rightNext
    pointer leftRoot rightRoot left right order closed st arguments rest first second tail environment
    found secondFound env bounds firstAtomic secondAtomic names fuel steps pending hits s m caller b w dynamic symbol
    state enough room layout instanceEq kind

/-- Complete actual READ/source application → collect16/drop/EQ after either original mixed-GC outcome.
    The existing common raw state and actual mark≥8192 discharge every selected
    atomic-fetch duty; no separate field-oldness or numeric-load premise remains.
    All source fetches, original mixed-order outcomes, complete returned runtime,
    resources and ordered host effects are retained. Smaller marks and full
    original metadata/alias/recursive/host correspondence remain open. -/
theorem raw_read_application_collect_then_eq_halfword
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
    (large : 8192≤st.data.next)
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
  have firstAtomic := raw_record_state_selected_outside (next:=leftNext) inputs.state large found
  have secondAtomic := raw_record_state_selected_outside (next:=leftNext) inputs.state large secondFound
  exact raw_read_application_collect_then_eq_selected read valid dataEq head sourceTail profile maximum
    inputs source costEq encoded capacity left arguments rest first second tail environment
    found secondFound firstAtomic secondAtomic symbol kind b address binding closure

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.raw_eq_after_mixed_gc_halfword
#print axioms SectorLisp.WasmBridge.RawGcBoundary.raw_projection_after_mixed_gc_halfword
#print axioms SectorLisp.WasmBridge.RawGcBoundary.raw_cons_after_mixed_gc_halfword
#print axioms SectorLisp.WasmBridge.RawGcBoundary.raw_read_application_collect_then_eq_halfword
