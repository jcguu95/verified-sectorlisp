import SectorLispWasm.RepairedRecordConcreteAnnotation
import SectorLispWasm.RepairedRecordCallAtomWidth
import SectorLispWasm.RepairedRecordNodeResources
import SectorLispWasm.RepairedRecordWordEncoding
import SectorLispWasm.RepairedRecordCertifiedSourceProperties
import SectorLispWasm.RepairedReadSourceCertificate

namespace SectorLisp.WasmBridge.RecordConcrete
open AssemblyConcrete RepairedReader RepairedReader.SourceHeap SlispCompiler.Wasm

/-- Initial source invariants for certificate construction. These describe
source heap allocation, widths, names and live environment; no machine run,
future state, child certificate or post-state resource is a field. -/
structure SourceCertificateStart (st : AssemblyLisp.EvalState) (before : SourceNames) (environment : Ptr) : Prop where
  valid : HeapInvariant st.data.heap st.data.next
  atoms : AtomicAtoms st
  offsets : NameOffsetsBelow before
  heapWidths : HeapAtomWidths st.data.heap
  fields : AtomicFieldWidths st
  liveEnvironment : OldPtr st.data.next environment
  environmentWidth : AtomWidth environment

/-- A finite global word-space bound, without an 8192-cell heap restriction. -/
def SourceWordCeilingFits (ceiling : EvaluationCeiling) : Prop :=
  32768+4*ceiling.heap ≤ 4294967296

private theorem environment_encodable {st : AssemblyLisp.EvalState} {before : SourceNames} {environment : Ptr}
    (initial : SourceCertificateStart st before environment) {ceiling : EvaluationCeiling}
    (heapBound : st.data.next ≤ ceiling.heap) (wordFits : SourceWordCeilingFits ceiling) : Encodable environment := by
  cases environment with
  | atom symbol => exact initial.environmentWidth
  | cell index =>
    have live := initial.liveEnvironment
    change index < st.data.next at live
    change 32768+4*index < 4294967296
    unfold SourceWordCeilingFits at wordFits
    omega

private theorem advance {st out : AssemblyLisp.EvalState} {before after : SourceNames} {environment result : Ptr}
    (initial : SourceCertificateStart st before environment)
    (heap : RecordHeap.EvalHeapResult st out result) (widths : RecordWidthResult out result after) :
    SourceCertificateStart out after environment :=
  ⟨heap.valid,heap.atomic,widths.offsets,widths.heap,widths.fields,
    oldPtr_mono heap.growth initial.liveEnvironment,initial.environmentWidth⟩

private theorem eval_facts {st out : AssemblyLisp.EvalState} {expression environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat} {before after : SourceNames}
    (source : RecordNamedEvalCost carriedMetadata st expression environment out result events cost before after)
    (initial : SourceCertificateStart st before environment) (limit : after.finish ≤ 32768) :
    RecordHeap.EvalHeapResult st out result ∧ RecordWidthResult out result after :=
  ⟨RecordMixedHeap.eval_heap carriedMetadata (record_named_eval_original source)
    initial.valid initial.atoms initial.liveEnvironment,
    record_eval_atom_widths source initial.offsets initial.heapWidths initial.fields initial.environmentWidth limit⟩

private theorem evlis_facts {st out : AssemblyLisp.EvalState} {arguments environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat} {before after : SourceNames}
    (source : RecordNamedEvlisCost carriedMetadata st arguments environment out result events cost before after)
    (initial : SourceCertificateStart st before environment) (limit : after.finish ≤ 32768) :
    RecordHeap.EvalHeapResult st out result ∧ RecordWidthResult out result after :=
  ⟨RecordMixedHeap.evlis_heap carriedMetadata (record_named_evlis_original source)
    initial.valid initial.atoms initial.liveEnvironment,
    record_evlis_atom_widths source initial.offsets initial.heapWidths initial.fields initial.environmentWidth limit⟩

private theorem evcon_facts {st out : AssemblyLisp.EvalState} {clauses environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat} {before after : SourceNames}
    (source : RecordNamedEvconCost carriedMetadata st clauses environment out result events cost before after)
    (initial : SourceCertificateStart st before environment) (limit : after.finish ≤ 32768) :
    RecordHeap.EvalHeapResult st out result ∧ RecordWidthResult out result after :=
  ⟨RecordMixedHeap.evcon_heap carriedMetadata (record_named_evcon_original source)
    initial.valid initial.atoms initial.liveEnvironment,
    record_evcon_atom_widths source initial.offsets initial.heapWidths initial.fields initial.environmentWidth limit⟩

private theorem apply_facts {st out : AssemblyLisp.EvalState} {function arguments environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat} {before after : SourceNames}
    (source : RecordNamedApplyCost carriedMetadata st function arguments environment out result events cost before after)
    (initial : SourceCertificateStart st before environment) (limit : after.finish ≤ 32768) :
    RecordHeap.EvalHeapResult st out result ∧ RecordWidthResult out result after :=
  ⟨RecordMixedHeap.apply_heap carriedMetadata (record_named_apply_original source)
    initial.valid initial.atoms initial.liveEnvironment,
    record_apply_atom_widths source initial.offsets initial.heapWidths initial.fields initial.environmentWidth limit⟩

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
    ∃ cost, RecordNamedReadCost carriedMetadata st.eval arguments first environment out.eval result events cost (names st) (names out) := by
  cases source with
  | realized found read =>
    obtain ⟨cost,costed⟩ := read_fields_cost_exists read
    refine ⟨cost,readerInput st,_,True.intro,rfl,rfl,rfl,rfl,?_⟩
    simpa only [readRawState,readerInput] using costed

private theorem print_named {st out : RuntimeEvalState} {arguments first environment result : Ptr}
    {events : List X86.BiosEvent}
    (source : PrintEffect browserPrintContext st arguments first environment out result events) :
    ∃ cost, RecordNamedPrintCost carriedMetadata st.eval arguments first environment out.eval result events cost (names st) (names out) := by
  cases source with
  | realized printed =>
    obtain ⟨cost,costed⟩ := print_builtin_cost_exists browserPrintContext (runtimeNames st) printed
    have decoded := print_builtin_word_decode costed
    refine ⟨cost,rfl,True.intro,?_⟩
    rw [actual_spelling]
    exact decoded.1

/-- Actual initialized corrected READ supplies all certificate-start invariants
and its expression atom width. Only its finite final atom frontier is supplied;
no named annotation, post-READ heap/width invariant or machine run is assumed. -/
theorem parsed_source_certificate_start (world : X86.BiosWorld)
    {parsed : AssemblyReader.ReaderState} {expression : Ptr} {events : List X86.BiosEvent}
    (read : AssemblyReader.ReadFields browserReaderContext (InitialSource.reader world) parsed expression events)
    (limit : parsed.finish ≤ 32768) :
    SourceCertificateStart parsed.eval (SourceNames.ofReader parsed) (.atom 0) ∧ AtomWidth expression := by
  have empty : HeapAtomWidths (InitialSource.reader world).eval.data.heap := by
    intro index p q found;cases found
  obtain ⟨offsets,heap,result,fields⟩ := read_fields_atom_widths browserReaderContext read
    (initial_record_offsets world) empty limit
  obtain ⟨raw,source,eq⟩ := read
  have valid : HeapInvariant parsed.eval.data.heap parsed.eval.data.next := by
    rw [eq]
    exact (read_invariant browserReaderContext source empty_heapInvariant).1
  have atoms : AtomicAtoms parsed.eval := by rw [eq];exact record_atomic_atoms raw
  exact ⟨⟨valid,atoms,offsets,heap,fields,True.intro,by change 0<32768;decide⟩,result⟩

/-- Every all18 corrected carried-state Eval constructs the complete existing
source certificate from initial source invariants and ONE entry tick/atom/word
budget. No per-node resources, GC certificate, PRINT width, named annotation,
child machine run or future state is a premise. This is certificate construction
for the typed carried interface; full raw-field/failure and arbitrary older
metadata/mixed-order witness completeness remain separate duties. -/
theorem eval_source_certificate_exists {st out : RuntimeEvalState} {expression environment result : Ptr}
    {events : List X86.BiosEvent}
    (source : Eval browserReaderContext browserPrintContext st expression environment out result events) :
    ∃ cost, RecordNamedEvalCost carriedMetadata st.eval expression environment out.eval result events cost (names st) (names out) ∧
      ∀ ceiling : EvaluationCeiling, SourceCertificateStart st.eval (names st) environment → AtomWidth expression →
        st.eval.data.next+cost ≤ ceiling.heap → (names out).finish ≤ ceiling.atoms → ceiling.atoms ≤ 32768 →
        SourceWordCeilingFits ceiling → RecordCertifiedEvalCost carriedMetadata ceiling st.eval expression environment out.eval result events cost (names st) (names out) := by
  refine Eval.rec
    (motive_1:=fun st expression environment out result events _=>∃ cost,
      RecordNamedEvalCost carriedMetadata st.eval expression environment out.eval result events cost (names st) (names out) ∧
      ∀ ceiling : EvaluationCeiling, SourceCertificateStart st.eval (names st) environment → AtomWidth expression →
        st.eval.data.next+cost ≤ ceiling.heap → (names out).finish ≤ ceiling.atoms → ceiling.atoms ≤ 32768 →
        SourceWordCeilingFits ceiling → RecordCertifiedEvalCost carriedMetadata ceiling st.eval expression environment out.eval result events cost (names st) (names out))
    (motive_2:=fun st arguments environment out result events _=>∃ cost,
      RecordNamedEvlisCost carriedMetadata st.eval arguments environment out.eval result events cost (names st) (names out) ∧
      ∀ ceiling : EvaluationCeiling, SourceCertificateStart st.eval (names st) environment →
        st.eval.data.next+cost ≤ ceiling.heap → (names out).finish ≤ ceiling.atoms → ceiling.atoms ≤ 32768 →
        SourceWordCeilingFits ceiling → RecordCertifiedEvlisCost carriedMetadata ceiling st.eval arguments environment out.eval result events cost (names st) (names out))
    (motive_3:=fun st clauses environment out result events _=>∃ cost,
      RecordNamedEvconCost carriedMetadata st.eval clauses environment out.eval result events cost (names st) (names out) ∧
      ∀ ceiling : EvaluationCeiling, SourceCertificateStart st.eval (names st) environment →
        st.eval.data.next+cost ≤ ceiling.heap → (names out).finish ≤ ceiling.atoms → ceiling.atoms ≤ 32768 →
        SourceWordCeilingFits ceiling → RecordCertifiedEvconCost carriedMetadata ceiling st.eval clauses environment out.eval result events cost (names st) (names out))
    (motive_4:=fun st function arguments environment out result events _=>∃ cost,
      RecordNamedApplyCost carriedMetadata st.eval function arguments environment out.eval result events cost (names st) (names out) ∧
      ∀ ceiling : EvaluationCeiling, SourceCertificateStart st.eval (names st) environment → AtomWidth function →
        st.eval.data.next+cost ≤ ceiling.heap → (names out).finish ≤ ceiling.atoms → ceiling.atoms ≤ 32768 →
        SourceWordCeilingFits ceiling → RecordCertifiedApplyCost carriedMetadata ceiling st.eval function arguments environment out.eval result events cost (names st) (names out))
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
      (record_evcon_node_resources named childBudget atoms).2
  · intro st st1 st2 address function arguments environment values result firstEvents secondEvents heap next root
      found notQuote notCond head tail gc ihHead ihTail
    obtain ⟨firstCost,first,firstCertificate⟩ := ihHead
    obtain ⟨secondCost,second,secondCertificate⟩ := ihTail
    obtain ⟨gcCost,costedGc⟩ := heap_collect_cost_exists (AssemblyLisp.car_first_heap_collect_erases gc)
    refine ⟨1+firstCost+secondCost+gcCost,.application found notQuote notCond first second costedGc,?_⟩
    intro ceiling initial width budget atoms space words
    change (names st2).finish ≤ ceiling.atoms at atoms
    have budgets := application_source_budgets first second costedGc budget
    obtain ⟨added,records,frontier⟩ := record_named_apply_cost_extension second
    have middleAtoms : (names st1).finish ≤ ceiling.atoms := by omega
    obtain ⟨headHeap,headWidths⟩ := evlis_facts first initial (by omega)
    have middle := advance initial headHeap headWidths
    have functionWidth := (fetch_atom_widths initial.heapWidths initial.fields found).1
    have certificates := application_gc_certificate_from_entry first second costedGc initial.valid initial.atoms
      initial.liveEnvironment gc budget atoms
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
    have resources := evlis_cons_source_resources first second budget atoms
    obtain ⟨headHeap,headWidths⟩ := eval_facts first initial (by have bound:=resources.2.2.1;omega)
    have middle := advance initial headHeap headWidths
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
    have resources := evcon_selected_source_resources first second budget atoms
    obtain ⟨headHeap,headWidths⟩ := eval_facts first initial (by have bound:=resources.2.2.1;omega)
    have middle := advance initial headHeap headWidths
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
    have resources := evcon_skipped_source_resources first second budget atoms
    obtain ⟨headHeap,headWidths⟩ := eval_facts first initial (by have bound:=resources.2.2.1;omega)
    have middle := advance initial headHeap headWidths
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
    have resources := anonymous_apply_source_resources costedBinding named budget atoms
    obtain ⟨boundHeap,boundLive,extension,growth⟩ := pairlis_invariant binding initial.valid initial.liveEnvironment
    obtain ⟨boundWidths,boundWidth⟩ := pairlis_atom_widths binding initial.heapWidths initial.environmentWidth
    have boundStart : SourceCertificateStart (runtimePairlis st st1).eval (names st) extended :=
      ⟨boundHeap,initial.atoms,initial.offsets,boundWidths,initial.fields,boundLive,boundWidth⟩
    have bodyWidth := (fetch_atom_widths boundStart.heapWidths boundStart.fields bodyFound).1
    exact .anonymous found parameterFields costedBinding current bodyFound
      (certificate ceiling boundStart bodyWidth resources.1 atoms space words) resources.2.1
      (environment_encodable initial (by omega) words) resources.2.2.2
  · intro st out symbol arguments environment function result events dispatch lookup child ih
    obtain ⟨lookupCost,costedLookup⟩ := assoc_cost_exists lookup
    obtain ⟨childCost,named,certificate⟩ := ih
    refine ⟨1+lookupCost+childCost,.resolve dispatch costedLookup named,?_⟩
    intro ceiling initial width budget atoms space words
    have childBudget : st.eval.data.next+childCost ≤ ceiling.heap := by omega
    have functionWidth := assoc_atom_width lookup initial.heapWidths
    exact .resolve dispatch costedLookup (certificate ceiling initial functionWidth childBudget atoms space words)
      width (record_apply_node_resources named childBudget atoms).2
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
    exact record_apply_read_certificate named dispatch first (by omega) atoms
  · intro st out symbol arguments environment p rest result events dispatch first primitive
    obtain ⟨cost,named⟩ := print_named primitive
    refine ⟨1+cost,.print dispatch first named,?_⟩
    intro ceiling initial width budget atoms space words
    have frame := (AssemblyPrinter.print_builtin_frame (print_builtin_cost_erases browserPrintContext (names st).spelling named.2.2)).1
    have resource : SourceNodeResources ceiling out.eval (names out) := ⟨by rw [frame];omega,atoms⟩
    exact .print dispatch first named primitive.word_fits resource

end SectorLisp.WasmBridge.RecordConcrete
#print axioms SectorLisp.WasmBridge.RecordConcrete.parsed_source_certificate_start
#print axioms SectorLisp.WasmBridge.RecordConcrete.eval_source_certificate_exists
