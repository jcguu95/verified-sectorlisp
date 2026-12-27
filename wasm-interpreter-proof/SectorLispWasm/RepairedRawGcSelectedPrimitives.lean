import SectorLispWasm.RepairedRawGcAtomicEqExecution

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm

/-- Both CAR and CDR execute completely after any original mixed-GC
    outcome, with only the two selected atomic-field duties. Their returned
    typed pointer follows the same actual allocation permutation; no equality
    of the distinct heaps, target fetch or allocated-result premise is assumed. -/
theorem raw_projection_after_mixed_gc_selected
    (src leftHeap rightHeap : Heap) (mark base leftNext rightNext : Nat)
    (pointer leftRoot rightRoot : Ptr)
    (left : C.HeapCollect mark src base pointer leftHeap leftNext leftRoot)
    (right : C.HeapCollect mark src base pointer rightHeap rightNext rightRoot)
    (order : mark≤base) (closed : OldClosed src mark)
    (st : AssemblyLisp.EvalState) (arguments rest first head tail environment : Ptr)
    (found : AssemblyLisp.fetch (AssemblyLisp.collect st leftHeap leftNext) arguments=some (first,rest))
    (field : AssemblyLisp.fetch (AssemblyLisp.collect st leftHeap leftNext) first=some (head,tail))
    (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds)
    (firstAtomic : FetchAtomicOutside mark leftNext arguments first rest)
    (fieldAtomic : FetchAtomicOutside mark leftNext first head tail)
    (names : SourceNames) (fuel : Nat) (steps pending hits : I32)
    (s : StoreRecord) (m : Memory) (caller : Frame) (b : HostBindings) (w : HostWorld)
    (dynamic : List (Nat × List X86.Byte)) (symbol : Nat)
    (state : RawRecordEvaluationState env bounds (AssemblyLisp.collect st rightHeap rightNext)
      names fuel steps pending hits s m dynamic)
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
  obtain ⟨shape,leftPlan,rightPlan,leftCount,rightCount,leftLayout,rightLayout,fields⟩ :=
    heap_collect_closed_field_bijection left right order closed
  have targetFirst := relocate_selected_fetch_outside (rightNext:=rightNext) leftCount fields found firstAtomic
  have targetField := relocate_selected_fetch_outside (rightNext:=rightNext) leftCount fields field fieldAtomic
  cases takeCar with
  | false =>
    obtain ⟨actions,run,post,encoded,effects⟩ := raw_apply_cdr_correct env bounds
      (AssemblyLisp.collect st rightHeap rightNext) names fuel steps pending hits s m caller b w dynamic
      symbol (mapPtr (relocate leftPlan rightPlan mark) arguments)
      (mapPtr (relocate leftPlan rightPlan mark) environment)
      (mapPtr (relocate leftPlan rightPlan mark) first) (mapPtr (relocate leftPlan rightPlan mark) rest)
      state positive instanceEq kind targetFirst
      (mapPtr (relocate leftPlan rightPlan mark) head) (mapPtr (relocate leftPlan rightPlan mark) tail) targetField
    exact ⟨shape,leftPlan,rightPlan,leftCount,rightCount,leftLayout,rightLayout,actions,run,post,encoded,effects⟩
  | true =>
    obtain ⟨actions,run,post,encoded,effects⟩ := raw_apply_car_correct env bounds
      (AssemblyLisp.collect st rightHeap rightNext) names fuel steps pending hits s m caller b w dynamic
      symbol (mapPtr (relocate leftPlan rightPlan mark) arguments)
      (mapPtr (relocate leftPlan rightPlan mark) environment)
      (mapPtr (relocate leftPlan rightPlan mark) first) (mapPtr (relocate leftPlan rightPlan mark) rest)
      state positive instanceEq kind targetFirst
      (mapPtr (relocate leftPlan rightPlan mark) head) (mapPtr (relocate leftPlan rightPlan mark) tail) targetField
    exact ⟨shape,leftPlan,rightPlan,leftCount,rightCount,leftLayout,rightLayout,actions,run,post,encoded,effects⟩

/-- ATOM's actual call preserves the original typed atom/cell test
    across either mixed-GC outcome, with only its selected fetch duty. -/
theorem raw_atom_after_mixed_gc_selected
    (src leftHeap rightHeap : Heap) (mark base leftNext rightNext : Nat)
    (pointer leftRoot rightRoot : Ptr)
    (left : C.HeapCollect mark src base pointer leftHeap leftNext leftRoot)
    (right : C.HeapCollect mark src base pointer rightHeap rightNext rightRoot)
    (order : mark≤base) (closed : OldClosed src mark)
    (st : AssemblyLisp.EvalState) (arguments rest first environment : Ptr)
    (found : AssemblyLisp.fetch (AssemblyLisp.collect st leftHeap leftNext) arguments=some (first,rest))
    (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds)
    (firstAtomic : FetchAtomicOutside mark leftNext arguments first rest)
    (names : SourceNames) (fuel : Nat) (steps pending hits : I32)
    (s : StoreRecord) (m : Memory) (caller : Frame) (b : HostBindings) (w : HostWorld)
    (dynamic : List (Nat × List X86.Byte)) (symbol : Nat)
    (state : RawRecordEvaluationState env bounds (AssemblyLisp.collect st rightHeap rightNext)
      names fuel steps pending hits s m dynamic)
    (positive : 0<fuel) (instanceEq : caller.inst=env.inst)
    (kind : AssemblyLisp.builtinKind symbol=.atom) :
    ∃ shape, ∃ leftPlan rightPlan : Plan shape,
      leftNext=mark+shape.cells ∧ rightNext=mark+shape.cells ∧
      LaidOut mark leftHeap mark leftRoot leftPlan ∧
      LaidOut mark rightHeap mark rightRoot rightPlan ∧
      ∃ actions, BrowserRun b actions
        ⟨s,caller,applyCall (.atom symbol)
          (mapPtr (relocate leftPlan rightPlan mark) arguments)
          (mapPtr (relocate leftPlan rightPlan mark) environment) caller,w⟩
        ⟨scanTickStore env.toScanRuntime s fuel steps,caller,
          [const32 (runtimeWord (AssemblyLisp.atomResult first))],hitWorld w 13⟩ ∧
      RawRecordEvaluationState env bounds (AssemblyLisp.collect st rightHeap rightNext)
        names (fuel-1) (steps+1) pending hits (scanTickStore env.toScanRuntime s fuel steps) m dynamic ∧
      Encodable (AssemblyLisp.atomResult first) ∧ EvaluationEffects w (hitWorld w 13) [] := by
  obtain ⟨shape,leftPlan,rightPlan,leftCount,rightCount,leftLayout,rightLayout,fields⟩ :=
    heap_collect_closed_field_bijection left right order closed
  have targetFirst := relocate_selected_fetch_outside (rightNext:=rightNext) leftCount fields found firstAtomic
  obtain ⟨actions,run,post,encoded,effects⟩ := raw_apply_atom_correct env bounds
    (AssemblyLisp.collect st rightHeap rightNext) names fuel steps pending hits s m caller b w dynamic
    symbol (mapPtr (relocate leftPlan rightPlan mark) arguments)
    (mapPtr (relocate leftPlan rightPlan mark) environment)
    (mapPtr (relocate leftPlan rightPlan mark) first) (mapPtr (relocate leftPlan rightPlan mark) rest)
    state positive instanceEq kind targetFirst
  have result := relocate_atom_result leftPlan rightPlan mark first
  have fixed : mapPtr (relocate leftPlan rightPlan mark) (AssemblyLisp.atomResult first)=
      AssemblyLisp.atomResult first := by
    cases first <;> rfl
  rw [fixed] at result
  rw [result] at run encoded
  exact ⟨shape,leftPlan,rightPlan,leftCount,rightCount,leftLayout,rightLayout,actions,run,post,encoded,effects⟩

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.raw_projection_after_mixed_gc_selected
#print axioms SectorLisp.WasmBridge.RawGcBoundary.raw_atom_after_mixed_gc_selected
