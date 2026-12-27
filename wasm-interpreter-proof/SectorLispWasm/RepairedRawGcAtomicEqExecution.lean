import SectorLispWasm.RepairedRawGcOutsideFetch
import SectorLispWasm.RepairedRawPrimitives

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm

/-- Full actual EQ across either original mixed-GC order uses outside-interval atomic
    decoded pointers only when its two actual fetch arguments are atomic.
    Cell arguments require no atomic-field condition. Target operand fetches,
    typed EQ, ticks, complete raw state and host effects are derived. -/
theorem raw_eq_after_mixed_gc_selected
    (src leftHeap rightHeap : Heap) (mark base leftNext rightNext : Nat)
    (pointer leftRoot rightRoot : Ptr)
    (left : C.HeapCollect mark src base pointer leftHeap leftNext leftRoot)
    (right : C.HeapCollect mark src base pointer rightHeap rightNext rightRoot)
    (order : mark≤base) (closed : OldClosed src mark)
    (st : AssemblyLisp.EvalState) (arguments rest first second tail environment : Ptr)
    (found : AssemblyLisp.fetch (AssemblyLisp.collect st leftHeap leftNext) arguments=some (first,rest))
    (secondFound : AssemblyLisp.fetch (AssemblyLisp.collect st leftHeap leftNext) rest=some (second,tail))
    (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds)
    (firstAtomic : FetchAtomicOutside mark leftNext arguments first rest)
    (secondAtomic : FetchAtomicOutside mark leftNext rest second tail)
    (names : SourceNames) (fuel : Nat) (steps pending hits : I32)
    (s : StoreRecord) (m : Memory) (caller : Frame) (b : HostBindings) (w : HostWorld)
    (dynamic : List (Nat × List X86.Byte)) (symbol : Nat)
    (state : RawRecordEvaluationState env bounds (AssemblyLisp.collect st rightHeap rightNext)
      names fuel steps pending hits s m dynamic)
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
  obtain ⟨shape,leftPlan,rightPlan,leftCount,rightCount,leftLayout,rightLayout,fields⟩ :=
    heap_collect_closed_field_bijection left right order closed
  have targetFirst := relocate_selected_fetch_outside (rightNext:=rightNext) leftCount fields found firstAtomic
  have targetSecond := relocate_selected_fetch_outside (rightNext:=rightNext) leftCount fields secondFound secondAtomic
  have firstFetch : AssemblyLisp.fetch (AssemblyLisp.collect st rightHeap rightNext)
      (mapPtr (relocate leftPlan rightPlan mark) arguments)=
      some (mapPtr (relocate leftPlan rightPlan mark) first,
        mapPtr (relocate leftPlan rightPlan mark) rest) := targetFirst
  have secondFetch : AssemblyLisp.fetch (AssemblyLisp.collect st rightHeap rightNext)
      (mapPtr (relocate leftPlan rightPlan mark) rest)=
      some (mapPtr (relocate leftPlan rightPlan mark) second,
        mapPtr (relocate leftPlan rightPlan mark) tail) := targetSecond
  obtain ⟨actions,run,post,encoded,effects⟩ := raw_apply_eq_correct env bounds
    (AssemblyLisp.collect st rightHeap rightNext) names fuel steps pending hits s m caller b w dynamic
    symbol (mapPtr (relocate leftPlan rightPlan mark) arguments)
    (mapPtr (relocate leftPlan rightPlan mark) environment)
    (mapPtr (relocate leftPlan rightPlan mark) first) (mapPtr (relocate leftPlan rightPlan mark) rest)
    state positive instanceEq kind firstFetch
    (mapPtr (relocate leftPlan rightPlan mark) second)
    (mapPtr (relocate leftPlan rightPlan mark) tail) secondFetch
  have result := relocate_eq_result leftPlan rightPlan mark first second
  have fixed : mapPtr (relocate leftPlan rightPlan mark) (AssemblyLisp.eqResult first second)=
      AssemblyLisp.eqResult first second := by
    unfold AssemblyLisp.eqResult
    split <;> rfl
  rw [fixed] at result
  rw [result] at run encoded
  exact ⟨shape,leftPlan,rightPlan,leftCount,rightCount,leftLayout,rightLayout,actions,run,post,encoded,effects⟩

/-- Compatibility result under the earlier global atomic duty. -/
theorem raw_eq_after_mixed_gc_atomic
    (src leftHeap rightHeap : Heap) (mark base leftNext rightNext : Nat)
    (pointer leftRoot rightRoot : Ptr)
    (left : C.HeapCollect mark src base pointer leftHeap leftNext leftRoot)
    (right : C.HeapCollect mark src base pointer rightHeap rightNext rightRoot)
    (order : mark≤base) (closed : OldClosed src mark)
    (st : AssemblyLisp.EvalState) (arguments rest first second tail environment : Ptr)
    (found : AssemblyLisp.fetch (AssemblyLisp.collect st leftHeap leftNext) arguments=some (first,rest))
    (secondFound : AssemblyLisp.fetch (AssemblyLisp.collect st leftHeap leftNext) rest=some (second,tail))
    (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds)
    (atomic : AtomicFieldsOld mark st)
    (names : SourceNames) (fuel : Nat) (steps pending hits : I32)
    (s : StoreRecord) (m : Memory) (caller : Frame) (b : HostBindings) (w : HostWorld)
    (dynamic : List (Nat × List X86.Byte)) (symbol : Nat)
    (state : RawRecordEvaluationState env bounds (AssemblyLisp.collect st rightHeap rightNext)
      names fuel steps pending hits s m dynamic)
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
  exact raw_eq_after_mixed_gc_selected src leftHeap rightHeap mark base leftNext rightNext
    pointer leftRoot rightRoot left right order closed st arguments rest first second tail environment
    found secondFound env bounds (fetch_atomic_old_outside (atomic_fields_old_selected atomic found))
    (fetch_atomic_old_outside (atomic_fields_old_selected atomic secondFound)) names fuel steps pending hits s m caller b w dynamic
    symbol state positive instanceEq kind


end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.raw_eq_after_mixed_gc_atomic

#print axioms SectorLisp.WasmBridge.RawGcBoundary.raw_eq_after_mixed_gc_selected
