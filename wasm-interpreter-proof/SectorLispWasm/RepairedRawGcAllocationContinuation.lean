import SectorLispWasm.RepairedRawGcAtomicEqExecution

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm

/-- The same typed field relation survives a corresponding allocation at
    any common frontier outside the copied region. Existing fields are retained;
    the new cell contains the related operands, without a new GC tree/layout. -/
theorem relocate_allocated_fields {shape : Shape} (left right : Plan shape) (mark frontier : Nat)
    (outside : mark+shape.cells≤frontier) {leftHeap rightHeap : Heap}
    (fields : ∀ address p q, leftHeap address=some (p,q) ↔
      rightHeap (relocate left right mark address)=
        some (mapPtr (relocate left right mark) p,mapPtr (relocate left right mark) q))
    (first second : Ptr) :
    ∀ address p q, write leftHeap frontier (first,second) address=some (p,q) ↔
      write rightHeap frontier (mapPtr (relocate left right mark) first,mapPtr (relocate left right mark) second)
        (relocate left right mark address)=
        some (mapPtr (relocate left right mark) p,mapPtr (relocate left right mark) q) := by
  have fixed := relocate_outside left right mark frontier (Or.inr outside)
  intro address p q
  by_cases same : address=frontier
  · subst address
    rw [fixed,write_here,write_here]
    constructor
    · intro equal
      exact congrArg (fun pair : Cell => some (mapPtr (relocate left right mark) pair.1,
        mapPtr (relocate left right mark) pair.2)) (Option.some.inj equal)
    · intro equal
      apply congrArg some
      apply Prod.ext
      · exact relocate_pointer_injective left right mark (congrArg Prod.fst (Option.some.inj equal))
      · exact relocate_pointer_injective left right mark (congrArg Prod.snd (Option.some.inj equal))
  · have different : relocate left right mark address≠frontier := by
      intro equal
      apply same
      apply relocate_injective left right mark
      exact equal.trans fixed.symm
    simpa only [write,ite_eq_right same,ite_eq_right different] using fields address p q

/-- Actual CONS after either original mixed-GC outcome allocates related
    operands at their common frontier and preserves the whole two-sided heap
    field relation for later callers. Both target fetches, two ticks, allocation,
    complete raw/name state, memory growth and host effects are constructed.
    Only selected atomic pairs require an outside-interval duty. GC-entry runtime,
    old-prefix closure and physical room remain explicit. -/
theorem raw_cons_after_mixed_gc_selected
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
  obtain ⟨shape,leftPlan,rightPlan,leftCount,rightCount,leftLayout,rightLayout,fields⟩ :=
    heap_collect_closed_field_bijection left right order closed
  have targetFirst := relocate_selected_fetch_outside (rightNext:=rightNext) leftCount fields found firstAtomic
  have targetSecond := relocate_selected_fetch_outside (rightNext:=rightNext) leftCount fields secondFound secondAtomic
  have frontierEq : leftNext=rightNext := leftCount.trans rightCount.symm
  have fixed : mapPtr (relocate leftPlan rightPlan mark) (.cell leftNext)=.cell rightNext := by
    change Ptr.cell (relocate leftPlan rightPlan mark leftNext)=Ptr.cell rightNext
    rw [relocate_outside leftPlan rightPlan mark leftNext (Or.inr (by omega)),frontierEq]
  have continued := relocate_allocated_fields leftPlan rightPlan mark rightNext (by omega) fields first second
  rw [←frontierEq] at continued
  obtain ⟨actions,s',run,post,growth,encoded,effects⟩ := raw_apply_cons_correct env bounds
    (AssemblyLisp.collect st rightHeap rightNext) names fuel steps pending hits s m caller b w dynamic
    symbol (mapPtr (relocate leftPlan rightPlan mark) arguments)
    (mapPtr (relocate leftPlan rightPlan mark) environment)
    (mapPtr (relocate leftPlan rightPlan mark) first) (mapPtr (relocate leftPlan rightPlan mark) rest)
    (mapPtr (relocate leftPlan rightPlan mark) second) (mapPtr (relocate leftPlan rightPlan mark) tail)
    state enough room layout instanceEq kind targetFirst targetSecond
  refine ⟨shape,leftPlan,rightPlan,leftCount,rightCount,leftLayout,rightLayout,?_,actions,s',?_,post,growth,?_,effects⟩
  · simpa only [frontierEq] using continued
  · simpa only [fixed,AssemblyLisp.collect,RepairedReader.applyCall,applyCall] using run
  · simpa only [fixed,AssemblyLisp.collect] using encoded

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.relocate_allocated_fields
#print axioms SectorLisp.WasmBridge.RawGcBoundary.raw_cons_after_mixed_gc_selected
