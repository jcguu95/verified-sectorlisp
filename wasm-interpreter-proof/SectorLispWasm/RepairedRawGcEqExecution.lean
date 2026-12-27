import SectorLispWasm.RepairedRawGcHeapCorrespondence
import SectorLispWasm.RepairedRawPrimitives

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm

/-- Two genuine original mixed-order GC outcomes supply the exact operand
fetches for a complete actual EQ Apply19 in the target heap. Distinct new-node
allocation orders are retained; EQ preserves the original source result. The
old-prefix closure and the target raw runtime state are explicit boundary duties,
not a claim that initialized recursive callers already establish them. -/
theorem raw_eq_after_mixed_gc
    (src leftHeap rightHeap : Heap) (mark base leftNext rightNext : Nat)
    (pointer leftRoot rightRoot : Ptr)
    (left : C.HeapCollect mark src base pointer leftHeap leftNext leftRoot)
    (right : C.HeapCollect mark src base pointer rightHeap rightNext rightRoot)
    (order : mark≤base) (closed : OldClosed src mark)
    (arguments rest : Nat) (first second tail environment : Ptr)
    (found : leftHeap arguments=some (first,.cell rest))
    (secondFound : leftHeap rest=some (second,tail))
    (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (st : AssemblyLisp.EvalState)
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
          (.cell (relocate leftPlan rightPlan mark arguments))
          (mapPtr (relocate leftPlan rightPlan mark) environment) caller,w⟩
        ⟨scanTickStore env.toScanRuntime s fuel steps,caller,
          [const32 (runtimeWord (AssemblyLisp.eqResult first second))],hitWorld w 11⟩ ∧
      RawRecordEvaluationState env bounds (AssemblyLisp.collect st rightHeap rightNext)
        names (fuel-1) (steps+1) pending hits (scanTickStore env.toScanRuntime s fuel steps) m dynamic ∧
      Encodable (AssemblyLisp.eqResult first second) ∧ EvaluationEffects w (hitWorld w 11) [] := by
  obtain ⟨shape,leftPlan,rightPlan,leftCount,rightCount,leftLayout,rightLayout,fields⟩ :=
    heap_collect_closed_field_bijection left right order closed
  have targetFirst := (fields arguments first (.cell rest)).1 found
  have targetSecond := (fields rest second tail).1 secondFound
  have firstFetch : AssemblyLisp.fetch (AssemblyLisp.collect st rightHeap rightNext)
      (.cell (relocate leftPlan rightPlan mark arguments))=
      some (mapPtr (relocate leftPlan rightPlan mark) first,
        .cell (relocate leftPlan rightPlan mark rest)) := targetFirst
  have secondFetch : AssemblyLisp.fetch (AssemblyLisp.collect st rightHeap rightNext)
      (.cell (relocate leftPlan rightPlan mark rest))=
      some (mapPtr (relocate leftPlan rightPlan mark) second,
        mapPtr (relocate leftPlan rightPlan mark) tail) := targetSecond
  obtain ⟨actions,run,post,encoded,effects⟩ := raw_apply_eq_correct env bounds
    (AssemblyLisp.collect st rightHeap rightNext) names fuel steps pending hits s m caller b w dynamic
    symbol (.cell (relocate leftPlan rightPlan mark arguments))
    (mapPtr (relocate leftPlan rightPlan mark) environment)
    (mapPtr (relocate leftPlan rightPlan mark) first) (.cell (relocate leftPlan rightPlan mark rest))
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

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.raw_eq_after_mixed_gc
