import SectorLispWasm.RepairedRecordHeapInvariant
import SectorLispWasm.RepairedEvalHeapInvariant
import SectorLisp.AssemblyCarFirstEval

namespace SectorLisp.WasmBridge.RepairedReader.SourceHeap.RecordHeap

abbrev EvalState := AssemblyLisp.EvalState

/-- Source postconditions for the original car-first evaluator. The saved
initial prefix survives collection; the frontier may shrink relative to an
intermediate state, but never below this invocation's initial frontier. -/
structure EvalHeapResult (st out : EvalState) (value : Ptr) : Prop where
  valid : HeapInvariant out.data.heap out.data.next
  live : OldPtr out.data.next value
  growth : st.data.next≤out.data.next
  old : OldAgree st.data.heap out.data.heap st.data.next
  atomic : AtomicAtoms out

def EvalHeapDuty (st out : EvalState) (environment value : Ptr) : Prop :=
  HeapInvariant st.data.heap st.data.next → AtomicAtoms st →
    OldPtr st.data.next environment → EvalHeapResult st out value

theorem extension_old {h out : Heap} {next : Nat}
    (valid : HeapInvariant h next) (extension : Extends h out) : OldAgree h out next := by
  intro address before
  obtain ⟨p,q,found⟩:=valid.filled address before
  exact (extension address (p,q) found).trans found.symm

theorem EvalHeapResult.atoms {st out : EvalState} {value : Ptr}
    (result : EvalHeapResult st out value) (_atoms : AtomicAtoms st) : AtomicAtoms out :=
  result.atomic

theorem EvalHeapResult.then {st middle out : EvalState} {first value : Ptr}
    (head : EvalHeapResult st middle first) (tail : EvalHeapResult middle out value) :
    EvalHeapResult st out value := by
  refine ⟨tail.valid,tail.live,Nat.le_trans head.growth tail.growth,?_,tail.atomic⟩
  intro address before
  have growth:=head.growth
  exact (tail.old address (by omega)).trans (head.old address before)

theorem unchanged_heap_result {st : EvalState} {value : Ptr}
    (atoms : AtomicAtoms st) (valid : HeapInvariant st.data.heap st.data.next) (live : OldPtr st.data.next value) :
    EvalHeapResult st st value :=
  ⟨valid,live,Nat.le_refl _,fun _ _=>rfl,atoms⟩

theorem allocated_heap_result {st : EvalState} {p q : Ptr}
    (atoms : AtomicAtoms st) (valid : HeapInvariant st.data.heap st.data.next)
    (head : OldPtr st.data.next p) (tail : OldPtr st.data.next q) :
    EvalHeapResult st (AssemblyLisp.alloc st p q) (.cell st.data.next) := by
  refine ⟨heapInvariant_write valid head tail,?_,?_,?_,atoms⟩
  · change st.data.next<st.data.next+1; omega
  · change st.data.next≤st.data.next+1; omega
  · exact extension_old valid (write_extends (valid.fresh _ (Nat.le_refl _)) (p,q))

/-- All eighteen car-first source constructors with corrected READ preserve the heap,
result liveness, initial prefix and atom-valued corrected fields. The only premises are
initial heap validity, atomic atoms and a live initial environment. -/
theorem eval_heap (metadata : PrimitiveSourceMetadata)
    {st out : EvalState} {expression environment value : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyLisp.CarFirst.Eval (recordPrimitiveEffects metadata)
      st expression environment out value events) : EvalHeapDuty st out environment value := by
  refine AssemblyLisp.CarFirst.Eval.rec
    (motive_1:=fun st _ environment out value _ _=>EvalHeapDuty st out environment value)
    (motive_2:=fun st _ environment out value _ _=>EvalHeapDuty st out environment value)
    (motive_3:=fun st _ environment out value _ _=>EvalHeapDuty st out environment value)
    (motive_4:=fun st _ _ environment out value _ _=>EvalHeapDuty st out environment value)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  · intro st environment valid atoms liveEnvironment
    exact unchanged_heap_result atoms valid True.intro
  · intro st symbol environment result nonzero lookup valid atoms liveEnvironment
    exact unchanged_heap_result atoms valid (assoc_live lookup valid)
  · intro st address arguments environment value rest expressionFields valueFields valid atoms liveEnvironment
    exact unchanged_heap_result atoms valid (evaluator_fetch_live valid atoms valueFields).1
  · intro st out address clauses environment result events expressionFields child ih valid atoms liveEnvironment
    exact ih valid atoms liveEnvironment
  · intro st st1 st2 address function arguments environment values result firstEvents secondEvents
      heap next root fetched notQuote notCond first second gc ihFirst ihSecond valid atoms liveEnvironment
    have head:=ihFirst valid atoms liveEnvironment
    have tail:=ihSecond head.valid (head.atoms atoms) (oldPtr_mono head.growth liveEnvironment)
    have combined:=head.then tail
    obtain ⟨gcValid,gcLive,gcOld,gcLower⟩:=gc_heap_invariant gc tail.valid combined.growth
    refine ⟨gcValid,gcLive,gcLower,?_,combined.atomic⟩
    intro address before
    exact (gcOld address before).trans (combined.old address before)
  · intro st environment valid atoms liveEnvironment
    exact unchanged_heap_result atoms valid True.intro
  · intro st st1 st2 arguments expression savedTail environment value values ev1 ev2
      nonempty fields first second ihFirst ihSecond valid atoms liveEnvironment
    have head:=ihFirst valid atoms liveEnvironment
    have tail:=ihSecond head.valid (head.atoms atoms) (oldPtr_mono head.growth liveEnvironment)
    exact (head.then tail).then (allocated_heap_result tail.atomic tail.valid (oldPtr_mono tail.growth head.live) tail.live)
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
      ⟨bindingValid,bindingLive,growth,extension_old valid extension,atoms⟩
    exact bound.then (ih bindingValid (bound.atoms atoms) bindingLive)
  · intro st out symbol arguments environment function result events dispatch lookup child ih valid atoms liveEnvironment
    exact ih valid atoms liveEnvironment
  · intro st symbol arguments environment p tail q rest dispatch first second valid atoms liveEnvironment
    apply unchanged_heap_result atoms valid
    simp only [AssemblyLisp.eqResult]
    split <;> trivial
  · intro st symbol arguments environment p tail q rest dispatch first second valid atoms liveEnvironment
    exact allocated_heap_result atoms valid (evaluator_fetch_live valid atoms first).1
      (evaluator_fetch_live valid atoms second).1
  · intro st symbol arguments environment p rest dispatch first valid atoms liveEnvironment
    apply unchanged_heap_result atoms valid
    cases p <;> trivial
  · intro st symbol arguments environment p rest x y dispatch first second valid atoms liveEnvironment
    exact unchanged_heap_result atoms valid (evaluator_fetch_live valid atoms second).1
  · intro st symbol arguments environment p rest x y dispatch first second valid atoms liveEnvironment
    exact unchanged_heap_result atoms valid (evaluator_fetch_live valid atoms second).2
  · intro st out symbol arguments environment p rest result events dispatch fields primitive valid atoms liveEnvironment
    obtain ⟨after,live,extension,growth,atomic⟩:=primitive_record_read_heap metadata primitive valid
    exact ⟨after,live,growth,extension_old valid extension,atomic⟩
  · intro st out symbol arguments environment p rest result events dispatch fields primitive valid atoms liveEnvironment
    obtain ⟨after,live,extension,growth,atomic⟩:=primitive_print_heap metadata primitive valid
    refine ⟨after,live,growth,extension_old valid extension,?_⟩
    intro symbol p q found
    rw [atomic] at found
    exact atoms symbol p q found

/-- All eighteen car-first source constructors with corrected READ preserve the heap,
result liveness, initial prefix and atom-valued corrected fields. The only premises are
initial heap validity, atomic atoms and a live initial environment. -/
theorem evlis_heap (metadata : PrimitiveSourceMetadata)
    {st out : EvalState} {expression environment value : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyLisp.CarFirst.Evlis (recordPrimitiveEffects metadata)
      st expression environment out value events) : EvalHeapDuty st out environment value := by
  refine AssemblyLisp.CarFirst.Evlis.rec
    (motive_1:=fun st _ environment out value _ _=>EvalHeapDuty st out environment value)
    (motive_2:=fun st _ environment out value _ _=>EvalHeapDuty st out environment value)
    (motive_3:=fun st _ environment out value _ _=>EvalHeapDuty st out environment value)
    (motive_4:=fun st _ _ environment out value _ _=>EvalHeapDuty st out environment value)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  · intro st environment valid atoms liveEnvironment
    exact unchanged_heap_result atoms valid True.intro
  · intro st symbol environment result nonzero lookup valid atoms liveEnvironment
    exact unchanged_heap_result atoms valid (assoc_live lookup valid)
  · intro st address arguments environment value rest expressionFields valueFields valid atoms liveEnvironment
    exact unchanged_heap_result atoms valid (evaluator_fetch_live valid atoms valueFields).1
  · intro st out address clauses environment result events expressionFields child ih valid atoms liveEnvironment
    exact ih valid atoms liveEnvironment
  · intro st st1 st2 address function arguments environment values result firstEvents secondEvents
      heap next root fetched notQuote notCond first second gc ihFirst ihSecond valid atoms liveEnvironment
    have head:=ihFirst valid atoms liveEnvironment
    have tail:=ihSecond head.valid (head.atoms atoms) (oldPtr_mono head.growth liveEnvironment)
    have combined:=head.then tail
    obtain ⟨gcValid,gcLive,gcOld,gcLower⟩:=gc_heap_invariant gc tail.valid combined.growth
    refine ⟨gcValid,gcLive,gcLower,?_,combined.atomic⟩
    intro address before
    exact (gcOld address before).trans (combined.old address before)
  · intro st environment valid atoms liveEnvironment
    exact unchanged_heap_result atoms valid True.intro
  · intro st st1 st2 arguments expression savedTail environment value values ev1 ev2
      nonempty fields first second ihFirst ihSecond valid atoms liveEnvironment
    have head:=ihFirst valid atoms liveEnvironment
    have tail:=ihSecond head.valid (head.atoms atoms) (oldPtr_mono head.growth liveEnvironment)
    exact (head.then tail).then (allocated_heap_result tail.atomic tail.valid (oldPtr_mono tail.growth head.live) tail.live)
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
      ⟨bindingValid,bindingLive,growth,extension_old valid extension,atoms⟩
    exact bound.then (ih bindingValid (bound.atoms atoms) bindingLive)
  · intro st out symbol arguments environment function result events dispatch lookup child ih valid atoms liveEnvironment
    exact ih valid atoms liveEnvironment
  · intro st symbol arguments environment p tail q rest dispatch first second valid atoms liveEnvironment
    apply unchanged_heap_result atoms valid
    simp only [AssemblyLisp.eqResult]
    split <;> trivial
  · intro st symbol arguments environment p tail q rest dispatch first second valid atoms liveEnvironment
    exact allocated_heap_result atoms valid (evaluator_fetch_live valid atoms first).1
      (evaluator_fetch_live valid atoms second).1
  · intro st symbol arguments environment p rest dispatch first valid atoms liveEnvironment
    apply unchanged_heap_result atoms valid
    cases p <;> trivial
  · intro st symbol arguments environment p rest x y dispatch first second valid atoms liveEnvironment
    exact unchanged_heap_result atoms valid (evaluator_fetch_live valid atoms second).1
  · intro st symbol arguments environment p rest x y dispatch first second valid atoms liveEnvironment
    exact unchanged_heap_result atoms valid (evaluator_fetch_live valid atoms second).2
  · intro st out symbol arguments environment p rest result events dispatch fields primitive valid atoms liveEnvironment
    obtain ⟨after,live,extension,growth,atomic⟩:=primitive_record_read_heap metadata primitive valid
    exact ⟨after,live,growth,extension_old valid extension,atomic⟩
  · intro st out symbol arguments environment p rest result events dispatch fields primitive valid atoms liveEnvironment
    obtain ⟨after,live,extension,growth,atomic⟩:=primitive_print_heap metadata primitive valid
    refine ⟨after,live,growth,extension_old valid extension,?_⟩
    intro symbol p q found
    rw [atomic] at found
    exact atoms symbol p q found

/-- All eighteen car-first source constructors with corrected READ preserve the heap,
result liveness, initial prefix and atom-valued corrected fields. The only premises are
initial heap validity, atomic atoms and a live initial environment. -/
theorem evcon_heap (metadata : PrimitiveSourceMetadata)
    {st out : EvalState} {expression environment value : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyLisp.CarFirst.Evcon (recordPrimitiveEffects metadata)
      st expression environment out value events) : EvalHeapDuty st out environment value := by
  refine AssemblyLisp.CarFirst.Evcon.rec
    (motive_1:=fun st _ environment out value _ _=>EvalHeapDuty st out environment value)
    (motive_2:=fun st _ environment out value _ _=>EvalHeapDuty st out environment value)
    (motive_3:=fun st _ environment out value _ _=>EvalHeapDuty st out environment value)
    (motive_4:=fun st _ _ environment out value _ _=>EvalHeapDuty st out environment value)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  · intro st environment valid atoms liveEnvironment
    exact unchanged_heap_result atoms valid True.intro
  · intro st symbol environment result nonzero lookup valid atoms liveEnvironment
    exact unchanged_heap_result atoms valid (assoc_live lookup valid)
  · intro st address arguments environment value rest expressionFields valueFields valid atoms liveEnvironment
    exact unchanged_heap_result atoms valid (evaluator_fetch_live valid atoms valueFields).1
  · intro st out address clauses environment result events expressionFields child ih valid atoms liveEnvironment
    exact ih valid atoms liveEnvironment
  · intro st st1 st2 address function arguments environment values result firstEvents secondEvents
      heap next root fetched notQuote notCond first second gc ihFirst ihSecond valid atoms liveEnvironment
    have head:=ihFirst valid atoms liveEnvironment
    have tail:=ihSecond head.valid (head.atoms atoms) (oldPtr_mono head.growth liveEnvironment)
    have combined:=head.then tail
    obtain ⟨gcValid,gcLive,gcOld,gcLower⟩:=gc_heap_invariant gc tail.valid combined.growth
    refine ⟨gcValid,gcLive,gcLower,?_,combined.atomic⟩
    intro address before
    exact (gcOld address before).trans (combined.old address before)
  · intro st environment valid atoms liveEnvironment
    exact unchanged_heap_result atoms valid True.intro
  · intro st st1 st2 arguments expression savedTail environment value values ev1 ev2
      nonempty fields first second ihFirst ihSecond valid atoms liveEnvironment
    have head:=ihFirst valid atoms liveEnvironment
    have tail:=ihSecond head.valid (head.atoms atoms) (oldPtr_mono head.growth liveEnvironment)
    exact (head.then tail).then (allocated_heap_result tail.atomic tail.valid (oldPtr_mono tail.growth head.live) tail.live)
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
      ⟨bindingValid,bindingLive,growth,extension_old valid extension,atoms⟩
    exact bound.then (ih bindingValid (bound.atoms atoms) bindingLive)
  · intro st out symbol arguments environment function result events dispatch lookup child ih valid atoms liveEnvironment
    exact ih valid atoms liveEnvironment
  · intro st symbol arguments environment p tail q rest dispatch first second valid atoms liveEnvironment
    apply unchanged_heap_result atoms valid
    simp only [AssemblyLisp.eqResult]
    split <;> trivial
  · intro st symbol arguments environment p tail q rest dispatch first second valid atoms liveEnvironment
    exact allocated_heap_result atoms valid (evaluator_fetch_live valid atoms first).1
      (evaluator_fetch_live valid atoms second).1
  · intro st symbol arguments environment p rest dispatch first valid atoms liveEnvironment
    apply unchanged_heap_result atoms valid
    cases p <;> trivial
  · intro st symbol arguments environment p rest x y dispatch first second valid atoms liveEnvironment
    exact unchanged_heap_result atoms valid (evaluator_fetch_live valid atoms second).1
  · intro st symbol arguments environment p rest x y dispatch first second valid atoms liveEnvironment
    exact unchanged_heap_result atoms valid (evaluator_fetch_live valid atoms second).2
  · intro st out symbol arguments environment p rest result events dispatch fields primitive valid atoms liveEnvironment
    obtain ⟨after,live,extension,growth,atomic⟩:=primitive_record_read_heap metadata primitive valid
    exact ⟨after,live,growth,extension_old valid extension,atomic⟩
  · intro st out symbol arguments environment p rest result events dispatch fields primitive valid atoms liveEnvironment
    obtain ⟨after,live,extension,growth,atomic⟩:=primitive_print_heap metadata primitive valid
    refine ⟨after,live,growth,extension_old valid extension,?_⟩
    intro symbol p q found
    rw [atomic] at found
    exact atoms symbol p q found

/-- All eighteen car-first source constructors with corrected READ preserve the heap,
result liveness, initial prefix and atom-valued corrected fields. The only premises are
initial heap validity, atomic atoms and a live initial environment. -/
theorem apply_heap (metadata : PrimitiveSourceMetadata)
    {st out : EvalState} {function arguments environment value : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyLisp.CarFirst.Apply (recordPrimitiveEffects metadata)
      st function arguments environment out value events) : EvalHeapDuty st out environment value := by
  refine AssemblyLisp.CarFirst.Apply.rec
    (motive_1:=fun st _ environment out value _ _=>EvalHeapDuty st out environment value)
    (motive_2:=fun st _ environment out value _ _=>EvalHeapDuty st out environment value)
    (motive_3:=fun st _ environment out value _ _=>EvalHeapDuty st out environment value)
    (motive_4:=fun st _ _ environment out value _ _=>EvalHeapDuty st out environment value)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  · intro st environment valid atoms liveEnvironment
    exact unchanged_heap_result atoms valid True.intro
  · intro st symbol environment result nonzero lookup valid atoms liveEnvironment
    exact unchanged_heap_result atoms valid (assoc_live lookup valid)
  · intro st address arguments environment value rest expressionFields valueFields valid atoms liveEnvironment
    exact unchanged_heap_result atoms valid (evaluator_fetch_live valid atoms valueFields).1
  · intro st out address clauses environment result events expressionFields child ih valid atoms liveEnvironment
    exact ih valid atoms liveEnvironment
  · intro st st1 st2 address function arguments environment values result firstEvents secondEvents
      heap next root fetched notQuote notCond first second gc ihFirst ihSecond valid atoms liveEnvironment
    have head:=ihFirst valid atoms liveEnvironment
    have tail:=ihSecond head.valid (head.atoms atoms) (oldPtr_mono head.growth liveEnvironment)
    have combined:=head.then tail
    obtain ⟨gcValid,gcLive,gcOld,gcLower⟩:=gc_heap_invariant gc tail.valid combined.growth
    refine ⟨gcValid,gcLive,gcLower,?_,combined.atomic⟩
    intro address before
    exact (gcOld address before).trans (combined.old address before)
  · intro st environment valid atoms liveEnvironment
    exact unchanged_heap_result atoms valid True.intro
  · intro st st1 st2 arguments expression savedTail environment value values ev1 ev2
      nonempty fields first second ihFirst ihSecond valid atoms liveEnvironment
    have head:=ihFirst valid atoms liveEnvironment
    have tail:=ihSecond head.valid (head.atoms atoms) (oldPtr_mono head.growth liveEnvironment)
    exact (head.then tail).then (allocated_heap_result tail.atomic tail.valid (oldPtr_mono tail.growth head.live) tail.live)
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
      ⟨bindingValid,bindingLive,growth,extension_old valid extension,atoms⟩
    exact bound.then (ih bindingValid (bound.atoms atoms) bindingLive)
  · intro st out symbol arguments environment function result events dispatch lookup child ih valid atoms liveEnvironment
    exact ih valid atoms liveEnvironment
  · intro st symbol arguments environment p tail q rest dispatch first second valid atoms liveEnvironment
    apply unchanged_heap_result atoms valid
    simp only [AssemblyLisp.eqResult]
    split <;> trivial
  · intro st symbol arguments environment p tail q rest dispatch first second valid atoms liveEnvironment
    exact allocated_heap_result atoms valid (evaluator_fetch_live valid atoms first).1
      (evaluator_fetch_live valid atoms second).1
  · intro st symbol arguments environment p rest dispatch first valid atoms liveEnvironment
    apply unchanged_heap_result atoms valid
    cases p <;> trivial
  · intro st symbol arguments environment p rest x y dispatch first second valid atoms liveEnvironment
    exact unchanged_heap_result atoms valid (evaluator_fetch_live valid atoms second).1
  · intro st symbol arguments environment p rest x y dispatch first second valid atoms liveEnvironment
    exact unchanged_heap_result atoms valid (evaluator_fetch_live valid atoms second).2
  · intro st out symbol arguments environment p rest result events dispatch fields primitive valid atoms liveEnvironment
    obtain ⟨after,live,extension,growth,atomic⟩:=primitive_record_read_heap metadata primitive valid
    exact ⟨after,live,growth,extension_old valid extension,atomic⟩
  · intro st out symbol arguments environment p rest result events dispatch fields primitive valid atoms liveEnvironment
    obtain ⟨after,live,extension,growth,atomic⟩:=primitive_print_heap metadata primitive valid
    refine ⟨after,live,growth,extension_old valid extension,?_⟩
    intro symbol p q found
    rw [atomic] at found
    exact atoms symbol p q found

end SectorLisp.WasmBridge.RepairedReader.SourceHeap.RecordHeap

#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.RecordHeap.eval_heap
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.RecordHeap.evlis_heap
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.RecordHeap.evcon_heap
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.RecordHeap.apply_heap
