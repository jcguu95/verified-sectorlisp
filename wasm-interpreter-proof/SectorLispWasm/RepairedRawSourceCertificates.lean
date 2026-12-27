import SectorLispWasm.RepairedRawConcreteAnnotation
import SectorLispWasm.RepairedRawCallAtomWidth
import SectorLispWasm.RepairedRawNodeResources
import SectorLispWasm.RepairedRawGcSourceCertificate
import SectorLispWasm.RepairedRawCertifiedSourceProperties

namespace SectorLisp.WasmBridge.RawConcrete
open AssemblyConcrete RepairedReader RepairedReader.SourceHeap SlispCompiler.Wasm

/-- Source-only widths and name boundaries needed to construct all18 raw
    certificates. No heap liveness, ordering, atomic-only fields, represented
    tree, future state, machine execution or child certificate is assumed. -/
structure SourceCertificateStart (st : AssemblyLisp.EvalState) (before : SourceNames) (environment : Ptr) : Prop where
  offsets : NameOffsetsBelow before
  heapWidths : HeapAtomWidths st.data.heap
  fields : AtomicFieldWidths st
  environmentWidth : AtomWidth environment
  environmentEncoded : Encodable environment

/-- Finite word capacity for fresh allocations, allowing heaps beyond AX's
    sixteen-bit PRINT window. -/
def SourceWordCeilingFits (ceiling : EvaluationCeiling) : Prop :=
  32768+4*ceiling.heap≤4294967296

/-- Finite Pairlis derives the new environment encoding from source allocation
    bounds. No represented post-heap or successful machine call is a premise. -/
theorem pairlis_source_result_encoded {st out : Lisp.State} {parameters arguments environment result : Ptr}
    {cost : Nat} {ceiling : EvaluationCeiling}
    (source : PairlisCost st parameters arguments environment out result cost)
    (encoded : Encodable environment) (bound : out.next≤ceiling.heap)
    (words : SourceWordCeilingFits ceiling) : Encodable result := by
  induction source with
  | nil => exact encoded
  | @binding st out parameters arguments environment p ps q qs result cost hp hq child ih =>
    apply ih ?_ bound
    have growth:=(pairlis_cost_bounds child).2
    have before : st.next+1<out.next := by dsimp only [Lisp.alloc] at growth;omega
    change 32768+4*(st.next+1)<4294967296
    unfold SourceWordCeilingFits at words
    omega

private theorem advance {st out : AssemblyLisp.EvalState} {before after : SourceNames} {environment result : Ptr}
    (initial : SourceCertificateStart st before environment) (widths : RecordWidthResult out result after) :
    SourceCertificateStart out after environment :=
  ⟨widths.offsets,widths.heap,widths.fields,initial.environmentWidth,initial.environmentEncoded⟩

private theorem eval_facts {st out : AssemblyLisp.EvalState} {expression environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat} {before after : SourceNames}
    (source : RawRecordNamedEvalCost carriedMetadata st expression environment out result events cost before after)
    (initial : SourceCertificateStart st before environment) (limit : after.finish≤32768) :
    RecordWidthResult out result after :=
  raw_record_eval_atom_widths source initial.offsets initial.heapWidths initial.fields initial.environmentWidth limit

private theorem evlis_facts {st out : AssemblyLisp.EvalState} {arguments environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat} {before after : SourceNames}
    (source : RawRecordNamedEvlisCost carriedMetadata st arguments environment out result events cost before after)
    (initial : SourceCertificateStart st before environment) (limit : after.finish≤32768) :
    RecordWidthResult out result after :=
  raw_record_evlis_atom_widths source initial.offsets initial.heapWidths initial.fields initial.environmentWidth limit

private theorem actual_spelling (st : RuntimeEvalState) : (names st).spelling=runtimeNames st := by
  funext offset
  change recordSpelling st.records offset=X86.lookupInitialOffset offset st.records
  induction st.records with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨symbol,name⟩
    simp only [recordSpelling,X86.lookupInitialOffset]
    rw [ih]
    simp only [eq_comm]

private theorem read_named {st out : RuntimeEvalState} {arguments first environment result : Ptr}
    {events : List X86.BiosEvent}
    (source : ReadEffect browserReaderContext st arguments first environment out result events) :
    ∃ cost, RawRecordNamedReadCost carriedMetadata st.eval arguments first environment out.eval result events cost (names st) (names out) := by
  cases source with
  | realized found read =>
    obtain ⟨cost,costed⟩ := read_raw_fields_cost_exists read
    refine ⟨cost,readerInput st,_,True.intro,rfl,rfl,rfl,rfl,?_⟩
    simpa only [readRawState,readerInput] using costed

private theorem print_named {st out : RuntimeEvalState} {arguments first environment result : Ptr}
    {events : List X86.BiosEvent}
    (source : PrintEffect browserPrintContext st arguments first environment out result events) :
    ∃ cost, RawRecordNamedPrintCost carriedMetadata st.eval arguments first environment out.eval result events cost (names st) (names out) := by
  cases source with
  | realized printed =>
    obtain ⟨cost,costed⟩ := print_builtin_cost_exists browserPrintContext (runtimeNames st) printed
    have decoded := print_builtin_word_decode costed
    refine ⟨cost,rfl,True.intro,?_⟩
    rw [actual_spelling]
    exact decoded.1

/-- All18 finite raw carried-source rules construct their own named costs and
    recursive certificates from initial source widths, one root heap/tick
    budget and final atom/word ceilings. Every child certificate, GC peak and
    PRINT returned-pointer width is derived. This source uses finite executable
    car-first GC and actual decoded PRINT AX; full original metadata, arbitrary
    PRINT aliases and mixed-order machine correspondence remain open. -/
theorem eval_source_certificate_exists {st out : RuntimeEvalState} {expression environment result : Ptr}
    {events : List X86.BiosEvent}
    (source : Eval browserReaderContext browserPrintContext st expression environment out result events) :
    ∃ cost, RawRecordNamedEvalCost carriedMetadata st.eval expression environment out.eval result events cost (names st) (names out) ∧
      ∀ ceiling : EvaluationCeiling, SourceCertificateStart st.eval (names st) environment → AtomWidth expression →
        st.eval.data.next+cost ≤ ceiling.heap → (names out).finish ≤ ceiling.atoms → ceiling.atoms ≤ 32768 →
        SourceWordCeilingFits ceiling → RawRecordCertifiedEvalCost carriedMetadata ceiling st.eval expression environment out.eval result events cost (names st) (names out) := by
  refine Eval.rec
    (motive_1:=fun st expression environment out result events _=>∃ cost,
      RawRecordNamedEvalCost carriedMetadata st.eval expression environment out.eval result events cost (names st) (names out) ∧
      ∀ ceiling : EvaluationCeiling, SourceCertificateStart st.eval (names st) environment → AtomWidth expression →
        st.eval.data.next+cost ≤ ceiling.heap → (names out).finish ≤ ceiling.atoms → ceiling.atoms ≤ 32768 →
        SourceWordCeilingFits ceiling → RawRecordCertifiedEvalCost carriedMetadata ceiling st.eval expression environment out.eval result events cost (names st) (names out))
    (motive_2:=fun st arguments environment out result events _=>∃ cost,
      RawRecordNamedEvlisCost carriedMetadata st.eval arguments environment out.eval result events cost (names st) (names out) ∧
      ∀ ceiling : EvaluationCeiling, SourceCertificateStart st.eval (names st) environment →
        st.eval.data.next+cost ≤ ceiling.heap → (names out).finish ≤ ceiling.atoms → ceiling.atoms ≤ 32768 →
        SourceWordCeilingFits ceiling → RawRecordCertifiedEvlisCost carriedMetadata ceiling st.eval arguments environment out.eval result events cost (names st) (names out))
    (motive_3:=fun st clauses environment out result events _=>∃ cost,
      RawRecordNamedEvconCost carriedMetadata st.eval clauses environment out.eval result events cost (names st) (names out) ∧
      ∀ ceiling : EvaluationCeiling, SourceCertificateStart st.eval (names st) environment →
        st.eval.data.next+cost ≤ ceiling.heap → (names out).finish ≤ ceiling.atoms → ceiling.atoms ≤ 32768 →
        SourceWordCeilingFits ceiling → RawRecordCertifiedEvconCost carriedMetadata ceiling st.eval clauses environment out.eval result events cost (names st) (names out))
    (motive_4:=fun st function arguments environment out result events _=>∃ cost,
      RawRecordNamedApplyCost carriedMetadata st.eval function arguments environment out.eval result events cost (names st) (names out) ∧
      ∀ ceiling : EvaluationCeiling, SourceCertificateStart st.eval (names st) environment → AtomWidth function →
        st.eval.data.next+cost ≤ ceiling.heap → (names out).finish ≤ ceiling.atoms → ceiling.atoms ≤ 32768 →
        SourceWordCeilingFits ceiling → RawRecordCertifiedApplyCost carriedMetadata ceiling st.eval function arguments environment out.eval result events cost (names st) (names out))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  · intro st environment
    refine ⟨1,.nil _ _ _,?_⟩
    intro ceiling initial width budget atoms space words
    exact .nil _ _ _ ⟨by omega,atoms⟩
  · intro st symbol environment result nonzero lookup
    obtain ⟨cost,costed⟩ := assoc_cost_exists lookup
    refine ⟨1+cost,.symbol nonzero costed,?_⟩
    intro ceiling initial width budget atoms space words
    exact .symbol nonzero costed width ⟨by omega,atoms⟩
  · intro st address arguments environment value rest found valueFound
    refine ⟨1,.quoted found valueFound,?_⟩
    intro ceiling initial width budget atoms space words
    exact .quoted found valueFound ⟨by omega,atoms⟩
  · intro st out address clauses environment result events found child ih
    obtain ⟨cost,named,certificate⟩ := ih
    refine ⟨1+cost,.conditional found named,?_⟩
    intro ceiling initial width budget atoms space words
    have childBudget : st.eval.data.next+cost ≤ ceiling.heap := by omega
    exact .conditional found (certificate ceiling initial childBudget atoms space words)
      (raw_record_evcon_node_resources named childBudget atoms).2
  · intro st st1 st2 address function arguments environment values result firstEvents secondEvents heap next root
      found notQuote notCond head tail gc ihHead ihTail
    obtain ⟨firstCost,first,firstCertificate⟩ := ihHead
    obtain ⟨secondCost,second,secondCertificate⟩ := ihTail
    obtain ⟨gcCost,costedGc⟩ := finite_heap_collect_cost_exists gc
    refine ⟨1+firstCost+secondCost+gcCost,.application found notQuote notCond first second costedGc,?_⟩
    intro ceiling initial width budget atoms space words
    change (names st2).finish ≤ ceiling.atoms at atoms
    have budgets := raw_application_source_budgets first second costedGc budget
    obtain ⟨added,records,frontier⟩ := raw_record_named_apply_cost_extension second
    have middleAtoms : (names st1).finish ≤ ceiling.atoms := by omega
    have headWidths := evlis_facts first initial (by omega)
    have middle := advance initial headWidths
    have functionWidth := (fetch_atom_widths initial.heapWidths initial.fields found).1
    obtain ⟨sourceFuel,copied,sourceCopy,heapEq,nextEq,rootEq⟩:=gc
    have certificates := raw_application_gc_certificate_from_entry_budget first second costedGc
      sourceCopy heapEq nextEq rootEq budget atoms
    exact .application found notQuote notCond
      (firstCertificate ceiling initial budgets.1 middleAtoms space words)
      (secondCertificate ceiling middle functionWidth budgets.2.1 atoms space words)
      costedGc certificates.1 certificates.2
  · intro st environment
    refine ⟨1,.nil _ _ _,?_⟩
    intro ceiling initial budget atoms space words
    exact .nil _ _ _ ⟨by omega,atoms⟩
  · intro st st1 st2 arguments expression savedTail environment value values ev1 ev2 nonzero found head tail ihHead ihTail
    obtain ⟨firstCost,first,firstCertificate⟩ := ihHead
    obtain ⟨secondCost,second,secondCertificate⟩ := ihTail
    refine ⟨2+firstCost+secondCost,.cons nonzero found first second,?_⟩
    intro ceiling initial budget atoms space words
    have resources := raw_evlis_cons_source_resources first second budget atoms
    have headWidths := eval_facts first initial (by have bound:=resources.2.2.1;omega)
    have middle := advance initial headWidths
    have expressionWidth := (fetch_atom_widths initial.heapWidths initial.fields found).1
    exact .cons nonzero found
      (firstCertificate ceiling initial expressionWidth resources.1 resources.2.2.1 space words)
      (secondCertificate ceiling middle resources.2.1 atoms space words) resources.2.2.2.2.2
  · intro st st1 st2 clauses clause rest test payload environment predicate currentClause currentRest ignored
      bodyTail body bodyRest result ev1 ev2 found clauseFound head nonzero current currentClauseFound bodyFound tail ihHead ihTail
    obtain ⟨firstCost,first,firstCertificate⟩ := ihHead
    obtain ⟨secondCost,second,secondCertificate⟩ := ihTail
    refine ⟨1+firstCost+secondCost,.selected found clauseFound first nonzero current currentClauseFound bodyFound second,?_⟩
    intro ceiling initial budget atoms space words
    have resources := raw_evcon_selected_source_resources first second budget atoms
    have headWidths := eval_facts first initial (by have bound:=resources.2.2.1;omega)
    have middle := advance initial headWidths
    have testWidth := (fetch_atom_widths initial.heapWidths initial.fields clauseFound).1
    have bodyWidth := (fetch_atom_widths middle.heapWidths middle.fields bodyFound).1
    exact .selected found clauseFound
      (firstCertificate ceiling initial testWidth resources.1 resources.2.2.1 space words) nonzero current currentClauseFound bodyFound
      (secondCertificate ceiling middle bodyWidth resources.2.1 atoms space words) resources.2.2.2.2.1
  · intro st st1 st2 clauses clause rest test payload environment ignored tail result ev1 ev2
      found clauseFound head current child ihHead ihTail
    obtain ⟨firstCost,first,firstCertificate⟩ := ihHead
    obtain ⟨secondCost,second,secondCertificate⟩ := ihTail
    refine ⟨1+firstCost+secondCost,.skipped found clauseFound first current second,?_⟩
    intro ceiling initial budget atoms space words
    have resources := raw_evcon_skipped_source_resources first second budget atoms
    have headWidths := eval_facts first initial (by have bound:=resources.2.2.1;omega)
    have middle := advance initial headWidths
    have testWidth := (fetch_atom_widths initial.heapWidths initial.fields clauseFound).1
    exact .skipped found clauseFound
      (firstCertificate ceiling initial testWidth resources.1 resources.2.2.1 space words) current
      (secondCertificate ceiling middle resources.2.1 atoms space words) resources.2.2.2.2.1
  · intro st st1 st2 address arguments environment tag functionTail parameters savedBodyTail ignored bodyTail body rest
      extended result events found parameterFields binding current bodyFound child ih
    obtain ⟨bindingCost,costedBinding⟩ := pairlis_cost_exists binding
    obtain ⟨childCost,named,certificate⟩ := ih
    refine ⟨1+bindingCost+childCost,.anonymous found parameterFields costedBinding current bodyFound named,?_⟩
    intro ceiling initial width budget atoms space words
    have resources := raw_anonymous_apply_source_resources costedBinding named budget atoms
    obtain ⟨boundWidths,boundWidth⟩ := pairlis_atom_widths binding initial.heapWidths initial.environmentWidth
    have boundEncoded := pairlis_source_result_encoded costedBinding initial.environmentEncoded resources.2.1 words
    have boundStart : SourceCertificateStart (runtimePairlis st st1).eval (names st) extended :=
      ⟨initial.offsets,boundWidths,initial.fields,boundWidth,boundEncoded⟩
    have bodyWidth := (fetch_atom_widths boundStart.heapWidths boundStart.fields bodyFound).1
    exact .anonymous found parameterFields costedBinding current bodyFound
      (certificate ceiling boundStart bodyWidth resources.1 atoms space words) resources.2.1
      initial.environmentEncoded resources.2.2.2
  · intro st out symbol arguments environment function result events dispatch lookup child ih
    obtain ⟨lookupCost,costedLookup⟩ := assoc_cost_exists lookup
    obtain ⟨childCost,named,certificate⟩ := ih
    refine ⟨1+lookupCost+childCost,.resolve dispatch costedLookup named,?_⟩
    intro ceiling initial width budget atoms space words
    have childBudget : st.eval.data.next+childCost ≤ ceiling.heap := by omega
    have functionWidth := assoc_atom_width lookup initial.heapWidths
    exact .resolve dispatch costedLookup (certificate ceiling initial functionWidth childBudget atoms space words)
      width (raw_record_apply_node_resources named childBudget atoms).2
  · intro st symbol arguments environment p tail q rest dispatch first second
    refine ⟨1,.eq dispatch first second,?_⟩
    intro ceiling initial width budget atoms space words
    exact .eq dispatch first second ⟨by omega,atoms⟩
  · intro st symbol arguments environment p tail q rest dispatch first second
    refine ⟨2,.cons dispatch first second,?_⟩
    intro ceiling initial width budget atoms space words
    exact .cons dispatch first second ⟨by dsimp only [AssemblyLisp.alloc,Lisp.alloc];omega,atoms⟩
  · intro st symbol arguments environment p rest dispatch first
    refine ⟨1,.atom dispatch first,?_⟩
    intro ceiling initial width budget atoms space words
    exact .atom dispatch first ⟨by omega,atoms⟩
  · intro st symbol arguments environment p rest x y dispatch first second
    refine ⟨1,.car dispatch first second,?_⟩
    intro ceiling initial width budget atoms space words
    exact .car dispatch first second ⟨by omega,atoms⟩
  · intro st symbol arguments environment p rest x y dispatch first second
    refine ⟨1,.cdr dispatch first second,?_⟩
    intro ceiling initial width budget atoms space words
    exact .cdr dispatch first second ⟨by omega,atoms⟩
  · intro st out symbol arguments environment p rest result events dispatch first primitive
    obtain ⟨cost,named⟩ := read_named primitive
    refine ⟨1+cost,.read dispatch first named,?_⟩
    intro ceiling initial width budget atoms space words
    have growth:=raw_record_named_read_heap_growth named
    exact .read dispatch first named ⟨by omega,atoms⟩
  · intro st out symbol arguments environment p rest result events dispatch first primitive
    obtain ⟨cost,named⟩ := print_named primitive
    refine ⟨1+cost,.print dispatch first named,?_⟩
    intro ceiling initial width budget atoms space words
    have frame := (AssemblyPrinter.print_builtin_frame (print_builtin_cost_erases browserPrintContext (names st).spelling named.2.2)).1
    have resource : SourceNodeResources ceiling out.eval (names out) := ⟨by rw [frame];omega,atoms⟩
    exact .print dispatch first named primitive.word_fits resource


end SectorLisp.WasmBridge.RawConcrete
#print axioms SectorLisp.WasmBridge.RawConcrete.pairlis_source_result_encoded
#print axioms SectorLisp.WasmBridge.RawConcrete.eval_source_certificate_exists
