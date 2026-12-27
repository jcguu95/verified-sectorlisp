import SectorLispWasm.RepairedEvalHeapInvariant
import SectorLispWasm.RepairedMixedGcHeapInvariant

namespace SectorLisp.WasmBridge.RepairedReader.SourceHeap.OriginalMixedHeap

/- Original frozen READ/PRINT effects and all18 constructors are retained.
Both original mixed-GC orders preserve the invocation prefix; no car-first
identity compatibility or refreshed atomic-field source is substituted. -/
/-- All eighteen original mixed-order source constructors preserve the heap,
result liveness, initial prefix and partial atomic map. The only premises are
initial heap validity, atomic atoms and a live initial environment. -/
theorem eval_heap (metadata : PrimitiveSourceMetadata)
    {st out : EvalState} {expression environment value : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyLisp.Eval (originalPrimitiveEffects metadata)
      st expression environment out value events) : EvalHeapDuty st out environment value := by
  refine AssemblyLisp.Eval.rec
    (motive_1:=fun st _ environment out value _ _=>EvalHeapDuty st out environment value)
    (motive_2:=fun st _ environment out value _ _=>EvalHeapDuty st out environment value)
    (motive_3:=fun st _ environment out value _ _=>EvalHeapDuty st out environment value)
    (motive_4:=fun st _ _ environment out value _ _=>EvalHeapDuty st out environment value)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  · intro st environment valid atoms liveEnvironment
    exact unchanged_heap_result valid True.intro
  · intro st symbol environment result nonzero lookup valid atoms liveEnvironment
    exact unchanged_heap_result valid (assoc_live lookup valid)
  · intro st address arguments environment value rest expressionFields valueFields valid atoms liveEnvironment
    exact unchanged_heap_result valid (evaluator_fetch_live valid atoms valueFields).1
  · intro st out address clauses environment result events expressionFields child ih valid atoms liveEnvironment
    exact ih valid atoms liveEnvironment
  · intro st st1 st2 address function arguments environment values result firstEvents secondEvents
      heap next root fetched notQuote notCond first second gc ihFirst ihSecond valid atoms liveEnvironment
    have head:=ihFirst valid atoms liveEnvironment
    have tail:=ihSecond head.valid (head.atoms atoms) (oldPtr_mono head.growth liveEnvironment)
    have combined:=head.then tail
    obtain ⟨gcValid,gcLower,gcLive,gcOld,represented⟩:=MixedGC.heapCollect_valid gc tail.valid combined.growth tail.live
    refine ⟨gcValid,gcLive,gcLower,?_,combined.atomic⟩
    intro address before
    exact (gcOld address before).trans (combined.old address before)
  · intro st environment valid atoms liveEnvironment
    exact unchanged_heap_result valid True.intro
  · intro st st1 st2 arguments expression savedTail environment value values ev1 ev2
      nonempty fields first second ihFirst ihSecond valid atoms liveEnvironment
    have head:=ihFirst valid atoms liveEnvironment
    have tail:=ihSecond head.valid (head.atoms atoms) (oldPtr_mono head.growth liveEnvironment)
    exact (head.then tail).then (allocated_heap_result tail.valid (oldPtr_mono tail.growth head.live) tail.live)
  · intro st st1 st2 clauses clause rest test payload environment predicate currentClause currentRest ignored
      bodyTail body bodyRest result ev1 ev2 clausesFields clauseFields first nonzero currentFields
      currentClauseFields bodyFields second ihFirst ihSecond valid atoms liveEnvironment
    have head:=ihFirst valid atoms liveEnvironment
    exact head.then (ihSecond head.valid (head.atoms atoms) (oldPtr_mono head.growth liveEnvironment))
  · intro st st1 st2 clauses clause rest test payload environment ignored tail result ev1 ev2
      clausesFields clauseFields first currentFields second ihFirst ihSecond valid atoms liveEnvironment
    have head:=ihFirst valid atoms liveEnvironment
    exact head.then (ihSecond head.valid (head.atoms atoms) (oldPtr_mono head.growth liveEnvironment))
  · intro st st1 st2 address arguments environment tag functionTail parameters savedBodyTail ignored bodyTail
      body rest extended result events functionFields parameterFields binding currentFields bodyFields child
      ih valid atoms liveEnvironment
    obtain ⟨bindingValid,bindingLive,extension,growth⟩:=pairlis_invariant binding valid liveEnvironment
    have bound : EvalHeapResult st {st with data:=st1} extended :=
      ⟨bindingValid,bindingLive,growth,extension_old valid extension,rfl⟩
    exact bound.then (ih bindingValid (bound.atoms atoms) bindingLive)
  · intro st out symbol arguments environment function result events dispatch lookup child ih valid atoms liveEnvironment
    exact ih valid atoms liveEnvironment
  · intro st symbol arguments environment p tail q rest dispatch first second valid atoms liveEnvironment
    apply unchanged_heap_result valid
    simp only [AssemblyLisp.eqResult]
    split <;> trivial
  · intro st symbol arguments environment p tail q rest dispatch first second valid atoms liveEnvironment
    exact allocated_heap_result valid (evaluator_fetch_live valid atoms first).1
      (evaluator_fetch_live valid atoms second).1
  · intro st symbol arguments environment p rest dispatch first valid atoms liveEnvironment
    apply unchanged_heap_result valid
    cases p <;> trivial
  · intro st symbol arguments environment p rest x y dispatch first second valid atoms liveEnvironment
    exact unchanged_heap_result valid (evaluator_fetch_live valid atoms second).1
  · intro st symbol arguments environment p rest x y dispatch first second valid atoms liveEnvironment
    exact unchanged_heap_result valid (evaluator_fetch_live valid atoms second).2
  · intro st out symbol arguments environment p rest result events dispatch fields primitive valid atoms liveEnvironment
    obtain ⟨after,live,extension,growth,atomic⟩:=primitive_read_heap metadata primitive valid
    exact ⟨after,live,growth,extension_old valid extension,atomic⟩
  · intro st out symbol arguments environment p rest result events dispatch fields primitive valid atoms liveEnvironment
    obtain ⟨after,live,extension,growth,atomic⟩:=primitive_print_heap metadata primitive valid
    exact ⟨after,live,growth,extension_old valid extension,atomic⟩

/-- All eighteen original mixed-order source constructors preserve the heap,
result liveness, initial prefix and partial atomic map. The only premises are
initial heap validity, atomic atoms and a live initial environment. -/
theorem evlis_heap (metadata : PrimitiveSourceMetadata)
    {st out : EvalState} {expression environment value : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyLisp.Evlis (originalPrimitiveEffects metadata)
      st expression environment out value events) : EvalHeapDuty st out environment value := by
  refine AssemblyLisp.Evlis.rec
    (motive_1:=fun st _ environment out value _ _=>EvalHeapDuty st out environment value)
    (motive_2:=fun st _ environment out value _ _=>EvalHeapDuty st out environment value)
    (motive_3:=fun st _ environment out value _ _=>EvalHeapDuty st out environment value)
    (motive_4:=fun st _ _ environment out value _ _=>EvalHeapDuty st out environment value)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  · intro st environment valid atoms liveEnvironment
    exact unchanged_heap_result valid True.intro
  · intro st symbol environment result nonzero lookup valid atoms liveEnvironment
    exact unchanged_heap_result valid (assoc_live lookup valid)
  · intro st address arguments environment value rest expressionFields valueFields valid atoms liveEnvironment
    exact unchanged_heap_result valid (evaluator_fetch_live valid atoms valueFields).1
  · intro st out address clauses environment result events expressionFields child ih valid atoms liveEnvironment
    exact ih valid atoms liveEnvironment
  · intro st st1 st2 address function arguments environment values result firstEvents secondEvents
      heap next root fetched notQuote notCond first second gc ihFirst ihSecond valid atoms liveEnvironment
    have head:=ihFirst valid atoms liveEnvironment
    have tail:=ihSecond head.valid (head.atoms atoms) (oldPtr_mono head.growth liveEnvironment)
    have combined:=head.then tail
    obtain ⟨gcValid,gcLower,gcLive,gcOld,represented⟩:=MixedGC.heapCollect_valid gc tail.valid combined.growth tail.live
    refine ⟨gcValid,gcLive,gcLower,?_,combined.atomic⟩
    intro address before
    exact (gcOld address before).trans (combined.old address before)
  · intro st environment valid atoms liveEnvironment
    exact unchanged_heap_result valid True.intro
  · intro st st1 st2 arguments expression savedTail environment value values ev1 ev2
      nonempty fields first second ihFirst ihSecond valid atoms liveEnvironment
    have head:=ihFirst valid atoms liveEnvironment
    have tail:=ihSecond head.valid (head.atoms atoms) (oldPtr_mono head.growth liveEnvironment)
    exact (head.then tail).then (allocated_heap_result tail.valid (oldPtr_mono tail.growth head.live) tail.live)
  · intro st st1 st2 clauses clause rest test payload environment predicate currentClause currentRest ignored
      bodyTail body bodyRest result ev1 ev2 clausesFields clauseFields first nonzero currentFields
      currentClauseFields bodyFields second ihFirst ihSecond valid atoms liveEnvironment
    have head:=ihFirst valid atoms liveEnvironment
    exact head.then (ihSecond head.valid (head.atoms atoms) (oldPtr_mono head.growth liveEnvironment))
  · intro st st1 st2 clauses clause rest test payload environment ignored tail result ev1 ev2
      clausesFields clauseFields first currentFields second ihFirst ihSecond valid atoms liveEnvironment
    have head:=ihFirst valid atoms liveEnvironment
    exact head.then (ihSecond head.valid (head.atoms atoms) (oldPtr_mono head.growth liveEnvironment))
  · intro st st1 st2 address arguments environment tag functionTail parameters savedBodyTail ignored bodyTail
      body rest extended result events functionFields parameterFields binding currentFields bodyFields child
      ih valid atoms liveEnvironment
    obtain ⟨bindingValid,bindingLive,extension,growth⟩:=pairlis_invariant binding valid liveEnvironment
    have bound : EvalHeapResult st {st with data:=st1} extended :=
      ⟨bindingValid,bindingLive,growth,extension_old valid extension,rfl⟩
    exact bound.then (ih bindingValid (bound.atoms atoms) bindingLive)
  · intro st out symbol arguments environment function result events dispatch lookup child ih valid atoms liveEnvironment
    exact ih valid atoms liveEnvironment
  · intro st symbol arguments environment p tail q rest dispatch first second valid atoms liveEnvironment
    apply unchanged_heap_result valid
    simp only [AssemblyLisp.eqResult]
    split <;> trivial
  · intro st symbol arguments environment p tail q rest dispatch first second valid atoms liveEnvironment
    exact allocated_heap_result valid (evaluator_fetch_live valid atoms first).1
      (evaluator_fetch_live valid atoms second).1
  · intro st symbol arguments environment p rest dispatch first valid atoms liveEnvironment
    apply unchanged_heap_result valid
    cases p <;> trivial
  · intro st symbol arguments environment p rest x y dispatch first second valid atoms liveEnvironment
    exact unchanged_heap_result valid (evaluator_fetch_live valid atoms second).1
  · intro st symbol arguments environment p rest x y dispatch first second valid atoms liveEnvironment
    exact unchanged_heap_result valid (evaluator_fetch_live valid atoms second).2
  · intro st out symbol arguments environment p rest result events dispatch fields primitive valid atoms liveEnvironment
    obtain ⟨after,live,extension,growth,atomic⟩:=primitive_read_heap metadata primitive valid
    exact ⟨after,live,growth,extension_old valid extension,atomic⟩
  · intro st out symbol arguments environment p rest result events dispatch fields primitive valid atoms liveEnvironment
    obtain ⟨after,live,extension,growth,atomic⟩:=primitive_print_heap metadata primitive valid
    exact ⟨after,live,growth,extension_old valid extension,atomic⟩

/-- All eighteen original mixed-order source constructors preserve the heap,
result liveness, initial prefix and partial atomic map. The only premises are
initial heap validity, atomic atoms and a live initial environment. -/
theorem evcon_heap (metadata : PrimitiveSourceMetadata)
    {st out : EvalState} {expression environment value : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyLisp.Evcon (originalPrimitiveEffects metadata)
      st expression environment out value events) : EvalHeapDuty st out environment value := by
  refine AssemblyLisp.Evcon.rec
    (motive_1:=fun st _ environment out value _ _=>EvalHeapDuty st out environment value)
    (motive_2:=fun st _ environment out value _ _=>EvalHeapDuty st out environment value)
    (motive_3:=fun st _ environment out value _ _=>EvalHeapDuty st out environment value)
    (motive_4:=fun st _ _ environment out value _ _=>EvalHeapDuty st out environment value)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  · intro st environment valid atoms liveEnvironment
    exact unchanged_heap_result valid True.intro
  · intro st symbol environment result nonzero lookup valid atoms liveEnvironment
    exact unchanged_heap_result valid (assoc_live lookup valid)
  · intro st address arguments environment value rest expressionFields valueFields valid atoms liveEnvironment
    exact unchanged_heap_result valid (evaluator_fetch_live valid atoms valueFields).1
  · intro st out address clauses environment result events expressionFields child ih valid atoms liveEnvironment
    exact ih valid atoms liveEnvironment
  · intro st st1 st2 address function arguments environment values result firstEvents secondEvents
      heap next root fetched notQuote notCond first second gc ihFirst ihSecond valid atoms liveEnvironment
    have head:=ihFirst valid atoms liveEnvironment
    have tail:=ihSecond head.valid (head.atoms atoms) (oldPtr_mono head.growth liveEnvironment)
    have combined:=head.then tail
    obtain ⟨gcValid,gcLower,gcLive,gcOld,represented⟩:=MixedGC.heapCollect_valid gc tail.valid combined.growth tail.live
    refine ⟨gcValid,gcLive,gcLower,?_,combined.atomic⟩
    intro address before
    exact (gcOld address before).trans (combined.old address before)
  · intro st environment valid atoms liveEnvironment
    exact unchanged_heap_result valid True.intro
  · intro st st1 st2 arguments expression savedTail environment value values ev1 ev2
      nonempty fields first second ihFirst ihSecond valid atoms liveEnvironment
    have head:=ihFirst valid atoms liveEnvironment
    have tail:=ihSecond head.valid (head.atoms atoms) (oldPtr_mono head.growth liveEnvironment)
    exact (head.then tail).then (allocated_heap_result tail.valid (oldPtr_mono tail.growth head.live) tail.live)
  · intro st st1 st2 clauses clause rest test payload environment predicate currentClause currentRest ignored
      bodyTail body bodyRest result ev1 ev2 clausesFields clauseFields first nonzero currentFields
      currentClauseFields bodyFields second ihFirst ihSecond valid atoms liveEnvironment
    have head:=ihFirst valid atoms liveEnvironment
    exact head.then (ihSecond head.valid (head.atoms atoms) (oldPtr_mono head.growth liveEnvironment))
  · intro st st1 st2 clauses clause rest test payload environment ignored tail result ev1 ev2
      clausesFields clauseFields first currentFields second ihFirst ihSecond valid atoms liveEnvironment
    have head:=ihFirst valid atoms liveEnvironment
    exact head.then (ihSecond head.valid (head.atoms atoms) (oldPtr_mono head.growth liveEnvironment))
  · intro st st1 st2 address arguments environment tag functionTail parameters savedBodyTail ignored bodyTail
      body rest extended result events functionFields parameterFields binding currentFields bodyFields child
      ih valid atoms liveEnvironment
    obtain ⟨bindingValid,bindingLive,extension,growth⟩:=pairlis_invariant binding valid liveEnvironment
    have bound : EvalHeapResult st {st with data:=st1} extended :=
      ⟨bindingValid,bindingLive,growth,extension_old valid extension,rfl⟩
    exact bound.then (ih bindingValid (bound.atoms atoms) bindingLive)
  · intro st out symbol arguments environment function result events dispatch lookup child ih valid atoms liveEnvironment
    exact ih valid atoms liveEnvironment
  · intro st symbol arguments environment p tail q rest dispatch first second valid atoms liveEnvironment
    apply unchanged_heap_result valid
    simp only [AssemblyLisp.eqResult]
    split <;> trivial
  · intro st symbol arguments environment p tail q rest dispatch first second valid atoms liveEnvironment
    exact allocated_heap_result valid (evaluator_fetch_live valid atoms first).1
      (evaluator_fetch_live valid atoms second).1
  · intro st symbol arguments environment p rest dispatch first valid atoms liveEnvironment
    apply unchanged_heap_result valid
    cases p <;> trivial
  · intro st symbol arguments environment p rest x y dispatch first second valid atoms liveEnvironment
    exact unchanged_heap_result valid (evaluator_fetch_live valid atoms second).1
  · intro st symbol arguments environment p rest x y dispatch first second valid atoms liveEnvironment
    exact unchanged_heap_result valid (evaluator_fetch_live valid atoms second).2
  · intro st out symbol arguments environment p rest result events dispatch fields primitive valid atoms liveEnvironment
    obtain ⟨after,live,extension,growth,atomic⟩:=primitive_read_heap metadata primitive valid
    exact ⟨after,live,growth,extension_old valid extension,atomic⟩
  · intro st out symbol arguments environment p rest result events dispatch fields primitive valid atoms liveEnvironment
    obtain ⟨after,live,extension,growth,atomic⟩:=primitive_print_heap metadata primitive valid
    exact ⟨after,live,growth,extension_old valid extension,atomic⟩

/-- All eighteen original mixed-order source constructors preserve the heap,
result liveness, initial prefix and partial atomic map. The only premises are
initial heap validity, atomic atoms and a live initial environment. -/
theorem apply_heap (metadata : PrimitiveSourceMetadata)
    {st out : EvalState} {function arguments environment value : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyLisp.Apply (originalPrimitiveEffects metadata)
      st function arguments environment out value events) : EvalHeapDuty st out environment value := by
  refine AssemblyLisp.Apply.rec
    (motive_1:=fun st _ environment out value _ _=>EvalHeapDuty st out environment value)
    (motive_2:=fun st _ environment out value _ _=>EvalHeapDuty st out environment value)
    (motive_3:=fun st _ environment out value _ _=>EvalHeapDuty st out environment value)
    (motive_4:=fun st _ _ environment out value _ _=>EvalHeapDuty st out environment value)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  · intro st environment valid atoms liveEnvironment
    exact unchanged_heap_result valid True.intro
  · intro st symbol environment result nonzero lookup valid atoms liveEnvironment
    exact unchanged_heap_result valid (assoc_live lookup valid)
  · intro st address arguments environment value rest expressionFields valueFields valid atoms liveEnvironment
    exact unchanged_heap_result valid (evaluator_fetch_live valid atoms valueFields).1
  · intro st out address clauses environment result events expressionFields child ih valid atoms liveEnvironment
    exact ih valid atoms liveEnvironment
  · intro st st1 st2 address function arguments environment values result firstEvents secondEvents
      heap next root fetched notQuote notCond first second gc ihFirst ihSecond valid atoms liveEnvironment
    have head:=ihFirst valid atoms liveEnvironment
    have tail:=ihSecond head.valid (head.atoms atoms) (oldPtr_mono head.growth liveEnvironment)
    have combined:=head.then tail
    obtain ⟨gcValid,gcLower,gcLive,gcOld,represented⟩:=MixedGC.heapCollect_valid gc tail.valid combined.growth tail.live
    refine ⟨gcValid,gcLive,gcLower,?_,combined.atomic⟩
    intro address before
    exact (gcOld address before).trans (combined.old address before)
  · intro st environment valid atoms liveEnvironment
    exact unchanged_heap_result valid True.intro
  · intro st st1 st2 arguments expression savedTail environment value values ev1 ev2
      nonempty fields first second ihFirst ihSecond valid atoms liveEnvironment
    have head:=ihFirst valid atoms liveEnvironment
    have tail:=ihSecond head.valid (head.atoms atoms) (oldPtr_mono head.growth liveEnvironment)
    exact (head.then tail).then (allocated_heap_result tail.valid (oldPtr_mono tail.growth head.live) tail.live)
  · intro st st1 st2 clauses clause rest test payload environment predicate currentClause currentRest ignored
      bodyTail body bodyRest result ev1 ev2 clausesFields clauseFields first nonzero currentFields
      currentClauseFields bodyFields second ihFirst ihSecond valid atoms liveEnvironment
    have head:=ihFirst valid atoms liveEnvironment
    exact head.then (ihSecond head.valid (head.atoms atoms) (oldPtr_mono head.growth liveEnvironment))
  · intro st st1 st2 clauses clause rest test payload environment ignored tail result ev1 ev2
      clausesFields clauseFields first currentFields second ihFirst ihSecond valid atoms liveEnvironment
    have head:=ihFirst valid atoms liveEnvironment
    exact head.then (ihSecond head.valid (head.atoms atoms) (oldPtr_mono head.growth liveEnvironment))
  · intro st st1 st2 address arguments environment tag functionTail parameters savedBodyTail ignored bodyTail
      body rest extended result events functionFields parameterFields binding currentFields bodyFields child
      ih valid atoms liveEnvironment
    obtain ⟨bindingValid,bindingLive,extension,growth⟩:=pairlis_invariant binding valid liveEnvironment
    have bound : EvalHeapResult st {st with data:=st1} extended :=
      ⟨bindingValid,bindingLive,growth,extension_old valid extension,rfl⟩
    exact bound.then (ih bindingValid (bound.atoms atoms) bindingLive)
  · intro st out symbol arguments environment function result events dispatch lookup child ih valid atoms liveEnvironment
    exact ih valid atoms liveEnvironment
  · intro st symbol arguments environment p tail q rest dispatch first second valid atoms liveEnvironment
    apply unchanged_heap_result valid
    simp only [AssemblyLisp.eqResult]
    split <;> trivial
  · intro st symbol arguments environment p tail q rest dispatch first second valid atoms liveEnvironment
    exact allocated_heap_result valid (evaluator_fetch_live valid atoms first).1
      (evaluator_fetch_live valid atoms second).1
  · intro st symbol arguments environment p rest dispatch first valid atoms liveEnvironment
    apply unchanged_heap_result valid
    cases p <;> trivial
  · intro st symbol arguments environment p rest x y dispatch first second valid atoms liveEnvironment
    exact unchanged_heap_result valid (evaluator_fetch_live valid atoms second).1
  · intro st symbol arguments environment p rest x y dispatch first second valid atoms liveEnvironment
    exact unchanged_heap_result valid (evaluator_fetch_live valid atoms second).2
  · intro st out symbol arguments environment p rest result events dispatch fields primitive valid atoms liveEnvironment
    obtain ⟨after,live,extension,growth,atomic⟩:=primitive_read_heap metadata primitive valid
    exact ⟨after,live,growth,extension_old valid extension,atomic⟩
  · intro st out symbol arguments environment p rest result events dispatch fields primitive valid atoms liveEnvironment
    obtain ⟨after,live,extension,growth,atomic⟩:=primitive_print_heap metadata primitive valid
    exact ⟨after,live,growth,extension_old valid extension,atomic⟩


end SectorLisp.WasmBridge.RepairedReader.SourceHeap.OriginalMixedHeap
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.OriginalMixedHeap.eval_heap
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.OriginalMixedHeap.evlis_heap
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.OriginalMixedHeap.evcon_heap
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.OriginalMixedHeap.apply_heap
