import SectorLispWasm.RepairedRecordConcreteSource
import SectorLisp.AssemblyCarFirstGc

namespace SectorLisp.WasmBridge.RecordConcrete
open AssemblyConcrete

/-- Metadata adds no new choices to the carried-state relation: exact reader
records and PRINT spellings come from that relation's own actual source states.
This unrestricted projection is not an annotation theorem for arbitrary
existential metadata in the older EvalState-only source relation. -/
def carriedMetadata : PrimitiveSourceMetadata := ⟨fun _ _ => True,fun _ _ => True⟩
def names (st : RuntimeEvalState) : SourceNames := ⟨st.records,st.finish⟩

private theorem spelling_eq (st : RuntimeEvalState) : (names st).spelling=runtimeNames st := by
  funext offset
  change recordSpelling st.records offset=X86.lookupInitialOffset offset st.records
  induction st.records with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨symbol,name⟩
    simp only [recordSpelling,X86.lookupInitialOffset]
    rw [ih]
    simp only [eq_comm]

private theorem read_annotation {st out : RuntimeEvalState} {arguments first environment result : Ptr}
    {events : List X86.BiosEvent}
    (source : ReadEffect browserReaderContext st arguments first environment out result events) :
    ∃ cost, RecordNamedReadCost carriedMetadata st.eval arguments first environment out.eval result events cost
      (names st) (names out) := by
  cases source with
  | realized found read =>
    obtain ⟨cost,costed⟩ := read_fields_cost_exists read
    refine ⟨cost,readerInput st,_,True.intro,rfl,rfl,rfl,rfl,?_⟩
    simpa only [readRawState,readerInput] using costed

private theorem print_annotation {st out : RuntimeEvalState} {arguments first environment result : Ptr}
    {events : List X86.BiosEvent}
    (source : PrintEffect browserPrintContext st arguments first environment out result events) :
    ∃ cost, RecordNamedPrintCost carriedMetadata st.eval arguments first environment out.eval result events cost
      (names st) (names out) := by
  cases source with
  | realized printed =>
    obtain ⟨cost,costed⟩ := print_builtin_cost_exists browserPrintContext (runtimeNames st) printed
    have decoded := RepairedReader.print_builtin_word_decode costed
    refine ⟨cost,rfl,True.intro,?_⟩
    rw [spelling_eq]
    exact decoded.1

/-- Full all18 carried-state Eval derives exact named cost, preserving source
states, returned pointers and events. No annotation/cost, machine execution,
resource or certified-source premise appears. The source interface retains
car-first GC and the corrected atom-valued READ boundary. Raw-field/failure
coverage, arbitrary existential metadata and full machine correctness remain
separate open duties. -/
theorem eval_annotation {st out : RuntimeEvalState} {expression environment result : Ptr}
    {events : List X86.BiosEvent}
    (source : Eval browserReaderContext browserPrintContext st expression environment out result events) :
    ∃ cost, RecordNamedEvalCost carriedMetadata st.eval expression environment out.eval result events cost
      (names st) (names out) := by
  refine Eval.rec
    (motive_1:=fun st expression environment out result events _=>∃ cost,
      RecordNamedEvalCost carriedMetadata st.eval expression environment out.eval result events cost (names st) (names out))
    (motive_2:=fun st arguments environment out result events _=>∃ cost,
      RecordNamedEvlisCost carriedMetadata st.eval arguments environment out.eval result events cost (names st) (names out))
    (motive_3:=fun st clauses environment out result events _=>∃ cost,
      RecordNamedEvconCost carriedMetadata st.eval clauses environment out.eval result events cost (names st) (names out))
    (motive_4:=fun st function arguments environment out result events _=>∃ cost,
      RecordNamedApplyCost carriedMetadata st.eval function arguments environment out.eval result events cost (names st) (names out))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  · intro st environment;exact ⟨1,.nil _ _ _⟩
  · intro st symbol environment result nonzero lookup
    obtain ⟨cost,costed⟩ := assoc_cost_exists lookup
    exact ⟨1+cost,.symbol nonzero costed⟩
  · intro st address arguments environment value rest found valueFound
    exact ⟨1,.quoted found valueFound⟩
  · intro st out address clauses environment result events found child ih
    obtain ⟨cost,costed⟩ := ih
    exact ⟨1+cost,.conditional found costed⟩
  · intro st st1 st2 address function arguments environment values result firstEvents secondEvents heap next root
      found notQuote notCond head tail gc ihHead ihTail
    obtain ⟨firstCost,first⟩ := ihHead
    obtain ⟨secondCost,second⟩ := ihTail
    obtain ⟨gcCost,costedGc⟩ := heap_collect_cost_exists (AssemblyLisp.car_first_heap_collect_erases gc)
    exact ⟨1+firstCost+secondCost+gcCost,.application found notQuote notCond first second costedGc⟩
  · intro st environment;exact ⟨1,.nil _ _ _⟩
  · intro st st1 st2 arguments expression savedTail environment value values ev1 ev2 nonzero found head tail ihHead ihTail
    obtain ⟨firstCost,first⟩ := ihHead
    obtain ⟨secondCost,second⟩ := ihTail
    exact ⟨2+firstCost+secondCost,.cons nonzero found first second⟩
  · intro st st1 st2 clauses clause rest test payload environment predicate currentClause currentRest ignored
      bodyTail body bodyRest result ev1 ev2 found clauseFound head nonzero current currentClauseFound bodyFound tail ihHead ihTail
    obtain ⟨firstCost,first⟩ := ihHead
    obtain ⟨secondCost,second⟩ := ihTail
    exact ⟨1+firstCost+secondCost,.selected found clauseFound first nonzero current currentClauseFound bodyFound second⟩
  · intro st st1 st2 clauses clause rest test payload environment ignored tail result ev1 ev2
      found clauseFound head current child ihHead ihTail
    obtain ⟨firstCost,first⟩ := ihHead
    obtain ⟨secondCost,second⟩ := ihTail
    exact ⟨1+firstCost+secondCost,.skipped found clauseFound first current second⟩
  · intro st st1 st2 address arguments environment tag functionTail parameters savedBodyTail ignored bodyTail body rest
      extended result events found parameterFields binding current bodyFound child ih
    obtain ⟨bindingCost,costedBinding⟩ := pairlis_cost_exists binding
    obtain ⟨childCost,costedChild⟩ := ih
    exact ⟨1+bindingCost+childCost,.anonymous found parameterFields costedBinding current bodyFound costedChild⟩
  · intro st out symbol arguments environment function result events dispatch lookup child ih
    obtain ⟨lookupCost,costedLookup⟩ := assoc_cost_exists lookup
    obtain ⟨childCost,costedChild⟩ := ih
    exact ⟨1+lookupCost+childCost,.resolve dispatch costedLookup costedChild⟩
  · intro st symbol arguments environment p tail q rest dispatch first second;exact ⟨1,.eq dispatch first second⟩
  · intro st symbol arguments environment p tail q rest dispatch first second;exact ⟨2,.cons dispatch first second⟩
  · intro st symbol arguments environment p rest dispatch first;exact ⟨1,.atom dispatch first⟩
  · intro st symbol arguments environment p rest x y dispatch first second;exact ⟨1,.car dispatch first second⟩
  · intro st symbol arguments environment p rest x y dispatch first second;exact ⟨1,.cdr dispatch first second⟩
  · intro st out symbol arguments environment p rest result events dispatch first primitive
    obtain ⟨cost,costed⟩ := read_annotation primitive
    exact ⟨1+cost,.read dispatch first costed⟩
  · intro st out symbol arguments environment p rest result events dispatch first primitive
    obtain ⟨cost,costed⟩ := print_annotation primitive
    exact ⟨1+cost,.print dispatch first costed⟩

/-- Full all18 carried-state Evlis derives exact named cost, preserving source
states, returned pointers and events. No annotation/cost, machine execution,
resource or certified-source premise appears. The source interface retains
car-first GC and the corrected atom-valued READ boundary. Raw-field/failure
coverage, arbitrary existential metadata and full machine correctness remain
separate open duties. -/
theorem evlis_annotation {st out : RuntimeEvalState} {arguments environment result : Ptr}
    {events : List X86.BiosEvent}
    (source : Evlis browserReaderContext browserPrintContext st arguments environment out result events) :
    ∃ cost, RecordNamedEvlisCost carriedMetadata st.eval arguments environment out.eval result events cost
      (names st) (names out) := by
  refine Evlis.rec
    (motive_1:=fun st expression environment out result events _=>∃ cost,
      RecordNamedEvalCost carriedMetadata st.eval expression environment out.eval result events cost (names st) (names out))
    (motive_2:=fun st arguments environment out result events _=>∃ cost,
      RecordNamedEvlisCost carriedMetadata st.eval arguments environment out.eval result events cost (names st) (names out))
    (motive_3:=fun st clauses environment out result events _=>∃ cost,
      RecordNamedEvconCost carriedMetadata st.eval clauses environment out.eval result events cost (names st) (names out))
    (motive_4:=fun st function arguments environment out result events _=>∃ cost,
      RecordNamedApplyCost carriedMetadata st.eval function arguments environment out.eval result events cost (names st) (names out))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  · intro st environment;exact ⟨1,.nil _ _ _⟩
  · intro st symbol environment result nonzero lookup
    obtain ⟨cost,costed⟩ := assoc_cost_exists lookup
    exact ⟨1+cost,.symbol nonzero costed⟩
  · intro st address arguments environment value rest found valueFound
    exact ⟨1,.quoted found valueFound⟩
  · intro st out address clauses environment result events found child ih
    obtain ⟨cost,costed⟩ := ih
    exact ⟨1+cost,.conditional found costed⟩
  · intro st st1 st2 address function arguments environment values result firstEvents secondEvents heap next root
      found notQuote notCond head tail gc ihHead ihTail
    obtain ⟨firstCost,first⟩ := ihHead
    obtain ⟨secondCost,second⟩ := ihTail
    obtain ⟨gcCost,costedGc⟩ := heap_collect_cost_exists (AssemblyLisp.car_first_heap_collect_erases gc)
    exact ⟨1+firstCost+secondCost+gcCost,.application found notQuote notCond first second costedGc⟩
  · intro st environment;exact ⟨1,.nil _ _ _⟩
  · intro st st1 st2 arguments expression savedTail environment value values ev1 ev2 nonzero found head tail ihHead ihTail
    obtain ⟨firstCost,first⟩ := ihHead
    obtain ⟨secondCost,second⟩ := ihTail
    exact ⟨2+firstCost+secondCost,.cons nonzero found first second⟩
  · intro st st1 st2 clauses clause rest test payload environment predicate currentClause currentRest ignored
      bodyTail body bodyRest result ev1 ev2 found clauseFound head nonzero current currentClauseFound bodyFound tail ihHead ihTail
    obtain ⟨firstCost,first⟩ := ihHead
    obtain ⟨secondCost,second⟩ := ihTail
    exact ⟨1+firstCost+secondCost,.selected found clauseFound first nonzero current currentClauseFound bodyFound second⟩
  · intro st st1 st2 clauses clause rest test payload environment ignored tail result ev1 ev2
      found clauseFound head current child ihHead ihTail
    obtain ⟨firstCost,first⟩ := ihHead
    obtain ⟨secondCost,second⟩ := ihTail
    exact ⟨1+firstCost+secondCost,.skipped found clauseFound first current second⟩
  · intro st st1 st2 address arguments environment tag functionTail parameters savedBodyTail ignored bodyTail body rest
      extended result events found parameterFields binding current bodyFound child ih
    obtain ⟨bindingCost,costedBinding⟩ := pairlis_cost_exists binding
    obtain ⟨childCost,costedChild⟩ := ih
    exact ⟨1+bindingCost+childCost,.anonymous found parameterFields costedBinding current bodyFound costedChild⟩
  · intro st out symbol arguments environment function result events dispatch lookup child ih
    obtain ⟨lookupCost,costedLookup⟩ := assoc_cost_exists lookup
    obtain ⟨childCost,costedChild⟩ := ih
    exact ⟨1+lookupCost+childCost,.resolve dispatch costedLookup costedChild⟩
  · intro st symbol arguments environment p tail q rest dispatch first second;exact ⟨1,.eq dispatch first second⟩
  · intro st symbol arguments environment p tail q rest dispatch first second;exact ⟨2,.cons dispatch first second⟩
  · intro st symbol arguments environment p rest dispatch first;exact ⟨1,.atom dispatch first⟩
  · intro st symbol arguments environment p rest x y dispatch first second;exact ⟨1,.car dispatch first second⟩
  · intro st symbol arguments environment p rest x y dispatch first second;exact ⟨1,.cdr dispatch first second⟩
  · intro st out symbol arguments environment p rest result events dispatch first primitive
    obtain ⟨cost,costed⟩ := read_annotation primitive
    exact ⟨1+cost,.read dispatch first costed⟩
  · intro st out symbol arguments environment p rest result events dispatch first primitive
    obtain ⟨cost,costed⟩ := print_annotation primitive
    exact ⟨1+cost,.print dispatch first costed⟩

/-- Full all18 carried-state Evcon derives exact named cost, preserving source
states, returned pointers and events. No annotation/cost, machine execution,
resource or certified-source premise appears. The source interface retains
car-first GC and the corrected atom-valued READ boundary. Raw-field/failure
coverage, arbitrary existential metadata and full machine correctness remain
separate open duties. -/
theorem evcon_annotation {st out : RuntimeEvalState} {clauses environment result : Ptr}
    {events : List X86.BiosEvent}
    (source : Evcon browserReaderContext browserPrintContext st clauses environment out result events) :
    ∃ cost, RecordNamedEvconCost carriedMetadata st.eval clauses environment out.eval result events cost
      (names st) (names out) := by
  refine Evcon.rec
    (motive_1:=fun st expression environment out result events _=>∃ cost,
      RecordNamedEvalCost carriedMetadata st.eval expression environment out.eval result events cost (names st) (names out))
    (motive_2:=fun st arguments environment out result events _=>∃ cost,
      RecordNamedEvlisCost carriedMetadata st.eval arguments environment out.eval result events cost (names st) (names out))
    (motive_3:=fun st clauses environment out result events _=>∃ cost,
      RecordNamedEvconCost carriedMetadata st.eval clauses environment out.eval result events cost (names st) (names out))
    (motive_4:=fun st function arguments environment out result events _=>∃ cost,
      RecordNamedApplyCost carriedMetadata st.eval function arguments environment out.eval result events cost (names st) (names out))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  · intro st environment;exact ⟨1,.nil _ _ _⟩
  · intro st symbol environment result nonzero lookup
    obtain ⟨cost,costed⟩ := assoc_cost_exists lookup
    exact ⟨1+cost,.symbol nonzero costed⟩
  · intro st address arguments environment value rest found valueFound
    exact ⟨1,.quoted found valueFound⟩
  · intro st out address clauses environment result events found child ih
    obtain ⟨cost,costed⟩ := ih
    exact ⟨1+cost,.conditional found costed⟩
  · intro st st1 st2 address function arguments environment values result firstEvents secondEvents heap next root
      found notQuote notCond head tail gc ihHead ihTail
    obtain ⟨firstCost,first⟩ := ihHead
    obtain ⟨secondCost,second⟩ := ihTail
    obtain ⟨gcCost,costedGc⟩ := heap_collect_cost_exists (AssemblyLisp.car_first_heap_collect_erases gc)
    exact ⟨1+firstCost+secondCost+gcCost,.application found notQuote notCond first second costedGc⟩
  · intro st environment;exact ⟨1,.nil _ _ _⟩
  · intro st st1 st2 arguments expression savedTail environment value values ev1 ev2 nonzero found head tail ihHead ihTail
    obtain ⟨firstCost,first⟩ := ihHead
    obtain ⟨secondCost,second⟩ := ihTail
    exact ⟨2+firstCost+secondCost,.cons nonzero found first second⟩
  · intro st st1 st2 clauses clause rest test payload environment predicate currentClause currentRest ignored
      bodyTail body bodyRest result ev1 ev2 found clauseFound head nonzero current currentClauseFound bodyFound tail ihHead ihTail
    obtain ⟨firstCost,first⟩ := ihHead
    obtain ⟨secondCost,second⟩ := ihTail
    exact ⟨1+firstCost+secondCost,.selected found clauseFound first nonzero current currentClauseFound bodyFound second⟩
  · intro st st1 st2 clauses clause rest test payload environment ignored tail result ev1 ev2
      found clauseFound head current child ihHead ihTail
    obtain ⟨firstCost,first⟩ := ihHead
    obtain ⟨secondCost,second⟩ := ihTail
    exact ⟨1+firstCost+secondCost,.skipped found clauseFound first current second⟩
  · intro st st1 st2 address arguments environment tag functionTail parameters savedBodyTail ignored bodyTail body rest
      extended result events found parameterFields binding current bodyFound child ih
    obtain ⟨bindingCost,costedBinding⟩ := pairlis_cost_exists binding
    obtain ⟨childCost,costedChild⟩ := ih
    exact ⟨1+bindingCost+childCost,.anonymous found parameterFields costedBinding current bodyFound costedChild⟩
  · intro st out symbol arguments environment function result events dispatch lookup child ih
    obtain ⟨lookupCost,costedLookup⟩ := assoc_cost_exists lookup
    obtain ⟨childCost,costedChild⟩ := ih
    exact ⟨1+lookupCost+childCost,.resolve dispatch costedLookup costedChild⟩
  · intro st symbol arguments environment p tail q rest dispatch first second;exact ⟨1,.eq dispatch first second⟩
  · intro st symbol arguments environment p tail q rest dispatch first second;exact ⟨2,.cons dispatch first second⟩
  · intro st symbol arguments environment p rest dispatch first;exact ⟨1,.atom dispatch first⟩
  · intro st symbol arguments environment p rest x y dispatch first second;exact ⟨1,.car dispatch first second⟩
  · intro st symbol arguments environment p rest x y dispatch first second;exact ⟨1,.cdr dispatch first second⟩
  · intro st out symbol arguments environment p rest result events dispatch first primitive
    obtain ⟨cost,costed⟩ := read_annotation primitive
    exact ⟨1+cost,.read dispatch first costed⟩
  · intro st out symbol arguments environment p rest result events dispatch first primitive
    obtain ⟨cost,costed⟩ := print_annotation primitive
    exact ⟨1+cost,.print dispatch first costed⟩

/-- Full all18 carried-state Apply derives exact named cost, preserving source
states, returned pointers and events. No annotation/cost, machine execution,
resource or certified-source premise appears. The source interface retains
car-first GC and the corrected atom-valued READ boundary. Raw-field/failure
coverage, arbitrary existential metadata and full machine correctness remain
separate open duties. -/
theorem apply_annotation {st out : RuntimeEvalState} {function arguments environment result : Ptr}
    {events : List X86.BiosEvent}
    (source : Apply browserReaderContext browserPrintContext st function arguments environment out result events) :
    ∃ cost, RecordNamedApplyCost carriedMetadata st.eval function arguments environment out.eval result events cost
      (names st) (names out) := by
  refine Apply.rec
    (motive_1:=fun st expression environment out result events _=>∃ cost,
      RecordNamedEvalCost carriedMetadata st.eval expression environment out.eval result events cost (names st) (names out))
    (motive_2:=fun st arguments environment out result events _=>∃ cost,
      RecordNamedEvlisCost carriedMetadata st.eval arguments environment out.eval result events cost (names st) (names out))
    (motive_3:=fun st clauses environment out result events _=>∃ cost,
      RecordNamedEvconCost carriedMetadata st.eval clauses environment out.eval result events cost (names st) (names out))
    (motive_4:=fun st function arguments environment out result events _=>∃ cost,
      RecordNamedApplyCost carriedMetadata st.eval function arguments environment out.eval result events cost (names st) (names out))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  · intro st environment;exact ⟨1,.nil _ _ _⟩
  · intro st symbol environment result nonzero lookup
    obtain ⟨cost,costed⟩ := assoc_cost_exists lookup
    exact ⟨1+cost,.symbol nonzero costed⟩
  · intro st address arguments environment value rest found valueFound
    exact ⟨1,.quoted found valueFound⟩
  · intro st out address clauses environment result events found child ih
    obtain ⟨cost,costed⟩ := ih
    exact ⟨1+cost,.conditional found costed⟩
  · intro st st1 st2 address function arguments environment values result firstEvents secondEvents heap next root
      found notQuote notCond head tail gc ihHead ihTail
    obtain ⟨firstCost,first⟩ := ihHead
    obtain ⟨secondCost,second⟩ := ihTail
    obtain ⟨gcCost,costedGc⟩ := heap_collect_cost_exists (AssemblyLisp.car_first_heap_collect_erases gc)
    exact ⟨1+firstCost+secondCost+gcCost,.application found notQuote notCond first second costedGc⟩
  · intro st environment;exact ⟨1,.nil _ _ _⟩
  · intro st st1 st2 arguments expression savedTail environment value values ev1 ev2 nonzero found head tail ihHead ihTail
    obtain ⟨firstCost,first⟩ := ihHead
    obtain ⟨secondCost,second⟩ := ihTail
    exact ⟨2+firstCost+secondCost,.cons nonzero found first second⟩
  · intro st st1 st2 clauses clause rest test payload environment predicate currentClause currentRest ignored
      bodyTail body bodyRest result ev1 ev2 found clauseFound head nonzero current currentClauseFound bodyFound tail ihHead ihTail
    obtain ⟨firstCost,first⟩ := ihHead
    obtain ⟨secondCost,second⟩ := ihTail
    exact ⟨1+firstCost+secondCost,.selected found clauseFound first nonzero current currentClauseFound bodyFound second⟩
  · intro st st1 st2 clauses clause rest test payload environment ignored tail result ev1 ev2
      found clauseFound head current child ihHead ihTail
    obtain ⟨firstCost,first⟩ := ihHead
    obtain ⟨secondCost,second⟩ := ihTail
    exact ⟨1+firstCost+secondCost,.skipped found clauseFound first current second⟩
  · intro st st1 st2 address arguments environment tag functionTail parameters savedBodyTail ignored bodyTail body rest
      extended result events found parameterFields binding current bodyFound child ih
    obtain ⟨bindingCost,costedBinding⟩ := pairlis_cost_exists binding
    obtain ⟨childCost,costedChild⟩ := ih
    exact ⟨1+bindingCost+childCost,.anonymous found parameterFields costedBinding current bodyFound costedChild⟩
  · intro st out symbol arguments environment function result events dispatch lookup child ih
    obtain ⟨lookupCost,costedLookup⟩ := assoc_cost_exists lookup
    obtain ⟨childCost,costedChild⟩ := ih
    exact ⟨1+lookupCost+childCost,.resolve dispatch costedLookup costedChild⟩
  · intro st symbol arguments environment p tail q rest dispatch first second;exact ⟨1,.eq dispatch first second⟩
  · intro st symbol arguments environment p tail q rest dispatch first second;exact ⟨2,.cons dispatch first second⟩
  · intro st symbol arguments environment p rest dispatch first;exact ⟨1,.atom dispatch first⟩
  · intro st symbol arguments environment p rest x y dispatch first second;exact ⟨1,.car dispatch first second⟩
  · intro st symbol arguments environment p rest x y dispatch first second;exact ⟨1,.cdr dispatch first second⟩
  · intro st out symbol arguments environment p rest result events dispatch first primitive
    obtain ⟨cost,costed⟩ := read_annotation primitive
    exact ⟨1+cost,.read dispatch first costed⟩
  · intro st out symbol arguments environment p rest result events dispatch first primitive
    obtain ⟨cost,costed⟩ := print_annotation primitive
    exact ⟨1+cost,.print dispatch first costed⟩

end SectorLisp.WasmBridge.RecordConcrete
#print axioms SectorLisp.WasmBridge.RecordConcrete.eval_annotation
#print axioms SectorLisp.WasmBridge.RecordConcrete.evlis_annotation
#print axioms SectorLisp.WasmBridge.RecordConcrete.evcon_annotation
#print axioms SectorLisp.WasmBridge.RecordConcrete.apply_annotation
