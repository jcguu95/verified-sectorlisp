import SectorLispWasm.RepairedRecordNamedSourceProperties

namespace SectorLisp.WasmBridge

def RecordFieldDuty (st out : AssemblyLisp.EvalState) (before after : SourceNames) : Prop :=
  st.atomicFields = AssemblyReader.recordAtomicFields before.records →
    out.atomicFields = AssemblyReader.recordAtomicFields after.records

/-- Corrected READ derives final field/record coherence independently of its
initial field map. The exact named reader boundaries are retained. -/
theorem record_named_read_field_coherence {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {arguments first environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat} {before after : SourceNames}
    (source : RecordNamedReadCost metadata st arguments first environment out result events cost before after) :
    out.atomicFields = AssemblyReader.recordAtomicFields after.records := by
  obtain ⟨reader,final,boundary,initial,finish,old,new,read⟩ := source
  rw [←finish,←new]
  exact AssemblyReader.read_fields_atomic (read_fields_cost_erases read)

/-- Every existing named source constructor preserves the record-derived
atomic field map. READ refreshes it; PRINT, allocation, Pairlis and either
original mixed GC order preserve it. This does not assume a machine run or
claim complete source metadata annotation/certificate existence. -/
theorem record_named_eval_field_coherence {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat} {before after : SourceNames}
    (source : RecordNamedEvalCost metadata st expression environment out result events cost before after) :
    RecordFieldDuty st out before after := by
  refine RecordNamedEvalCost.rec
    (motive_1:=fun st _ _ out _ _ _ before after _=>RecordFieldDuty st out before after)
    (motive_2:=fun st _ _ out _ _ _ before after _=>RecordFieldDuty st out before after)
    (motive_3:=fun st _ _ out _ _ _ before after _=>RecordFieldDuty st out before after)
    (motive_4:=fun st _ _ _ out _ _ _ before after _=>RecordFieldDuty st out before after)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  · intro st environment names initial;exact initial
  · intro lookupCost st symbol environment result names nonzero lookup initial;exact initial
  · intro st address arguments environment value rest names first second initial;exact initial
  · intro childCost st out address clauses environment result events before after first child ih
    exact ih
  · intro firstCost gcCost secondCost st st1 st2 address function arguments environment values result
      firstEvents secondEvents heap next root before middle after first notQuote notCond head tail gc ihHead ihTail initial
    exact ihTail (ihHead initial)
  · intro st environment names initial;exact initial
  · intro firstCost secondCost st st1 st2 arguments expression savedTail environment value values
      ev1 ev2 before middle after nonempty fetched first second ihFirst ihSecond initial
    exact ihSecond (ihFirst initial)
  · intro firstCost secondCost st st1 st2 clauses clause rest test payload environment predicate
      currentClause currentRest ignored bodyTail body bodyRest result ev1 ev2 before middle after
      clausesFields clauseFields first nonzero currentFields currentClauseFields bodyFields second ihFirst ihSecond initial
    exact ihSecond (ihFirst initial)
  · intro firstCost secondCost st st1 st2 clauses clause rest test payload environment ignored tail
      result ev1 ev2 before middle after clausesFields clauseFields first currentFields second ihFirst ihSecond initial
    exact ihSecond (ihFirst initial)
  · intro bindingCost childCost st st1 st2 address arguments environment tag functionTail parameters savedBodyTail
      ignored bodyTail body rest extended result events before after functionFields parameterFields binding
      currentFields bodyFields child ih initial
    exact ih initial
  · intro childCost lookupCost st out symbol arguments environment function result events before after
      dispatch lookup child ih
    exact ih
  · intro st symbol arguments environment p tail q rest names dispatch first second initial;exact initial
  · intro st symbol arguments environment p tail q rest names dispatch first second initial;exact initial
  · intro st symbol arguments environment p rest names dispatch first initial;exact initial
  · intro st symbol arguments environment p rest x y names dispatch first second initial;exact initial
  · intro st symbol arguments environment p rest x y names dispatch first second initial;exact initial
  · intro primitiveCost st out symbol arguments environment p rest result events before after
      dispatch fetched primitive initial
    exact record_named_read_field_coherence primitive
  · intro primitiveCost st out symbol arguments environment p rest result events before after
      dispatch fetched primitive initial
    obtain ⟨same,metadata,print⟩ := primitive
    have original := print_builtin_cost_erases browserPrintContext before.spelling print
    have frame := AssemblyPrinter.print_builtin_frame original
    rw [frame.2.1,same]
    exact initial

/-- Actual initialized READ supplies the initial coherence, and all18 named
Eval branches derive the final map. No initial/final field-map premise is
needed. Metadata annotation existence remains a separate open obligation. -/
theorem record_parsed_field_coherence (world : X86.BiosWorld)
    {metadata : PrimitiveSourceMetadata} {parsed : AssemblyReader.ReaderState}
    {expression result : Ptr} {out : AssemblyLisp.EvalState}
    {readEvents evalEvents : List X86.BiosEvent} {cost : Nat} {after : SourceNames}
    (read : AssemblyReader.ReadFields browserReaderContext (InitialSource.reader world)
      parsed expression readEvents)
    (eval : RecordNamedEvalCost metadata parsed.eval expression (.atom 0) out result evalEvents cost
      (SourceNames.ofReader parsed) after) :
    out.atomicFields = AssemblyReader.recordAtomicFields after.records := by
  exact record_named_eval_field_coherence eval (AssemblyReader.read_fields_atomic read)

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.record_named_read_field_coherence
#print axioms SectorLisp.WasmBridge.record_named_eval_field_coherence
#print axioms SectorLisp.WasmBridge.record_parsed_field_coherence
