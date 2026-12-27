import SectorLispWasm.RepairedRecordPrimitiveLift

namespace SectorLisp.WasmBridge.FieldLift

macro "field_lift_branches" stable:term : tactic => `(tactic| (
  next =>
    intro st environment names coherent
    exact ⟨coherent,.nil _ _ _⟩
  next =>
    intro lookupCost st symbol environment result names nonzero lookup coherent
    exact ⟨coherent,.symbol nonzero lookup⟩
  next =>
    intro st address arguments environment value rest names first second coherent
    exact ⟨coherent,.quoted (fetch (names:=names) coherent first) (fetch (names:=names) coherent second)⟩
  next =>
    intro childCost st out address clauses environment result events before after first child ih coherent
    have lifted:=ih coherent
    exact ⟨lifted.1,.conditional (fetch (names:=before) coherent first) lifted.2⟩
  next =>
    intro firstCost gcCost secondCost st st1 st2 address function arguments environment values result
      firstEvents secondEvents heap next root before middle after first notQuote notCond head tail gc ihHead ihTail coherent
    have liftedHead:=ihHead coherent
    have liftedTail:=ihTail liftedHead.1
    exact ⟨liftedTail.1,.application (fetch (names:=before) coherent first) notQuote notCond liftedHead.2 liftedTail.2 gc⟩
  next =>
    intro st environment names coherent
    exact ⟨coherent,.nil _ _ _⟩
  next =>
    intro firstCost secondCost st st1 st2 arguments expression savedTail environment value values
      ev1 ev2 before middle after nonempty fetched first second ihFirst ihSecond coherent
    have liftedFirst:=ihFirst coherent
    have liftedSecond:=ihSecond liftedFirst.1
    exact ⟨liftedSecond.1,.cons nonempty (fetch (names:=before) coherent fetched) liftedFirst.2 liftedSecond.2⟩
  next =>
    intro firstCost secondCost st st1 st2 clauses clause rest test payload environment predicate
      currentClause currentRest ignored bodyTail body bodyRest result ev1 ev2 before middle after
      clausesFields clauseFields first nonzero currentFields currentClauseFields bodyFields second ihFirst ihSecond coherent
    have liftedFirst:=ihFirst coherent
    have liftedSecond:=ihSecond liftedFirst.1
    exact ⟨liftedSecond.1,.selected (fetch (names:=before) coherent clausesFields)
      (fetch (names:=before) coherent clauseFields) liftedFirst.2 nonzero
      (fetch (names:=middle) liftedFirst.1 currentFields) (fetch (names:=middle) liftedFirst.1 currentClauseFields)
      (fetch (names:=middle) liftedFirst.1 bodyFields) liftedSecond.2⟩
  next =>
    intro firstCost secondCost st st1 st2 clauses clause rest test payload environment ignored tail
      result ev1 ev2 before middle after clausesFields clauseFields first currentFields second ihFirst ihSecond coherent
    have liftedFirst:=ihFirst coherent
    have liftedSecond:=ihSecond liftedFirst.1
    exact ⟨liftedSecond.1,.skipped (fetch (names:=before) coherent clausesFields)
      (fetch (names:=before) coherent clauseFields) liftedFirst.2
      (fetch (names:=middle) liftedFirst.1 currentFields) liftedSecond.2⟩
  next =>
    intro bindingCost childCost st st1 st2 address arguments environment tag functionTail parameters savedBodyTail
      ignored bodyTail body rest extended result events before after functionFields parameterFields binding
      currentFields bodyFields child ih coherent
    have lifted:=ih coherent
    exact ⟨lifted.1,.anonymous (fetch (names:=before) coherent functionFields)
      (fetch (names:=before) coherent parameterFields) binding
      (fetch (names:=before) (st:={st with data:=st1}) coherent currentFields)
      (fetch (names:=before) (st:={st with data:=st1}) coherent bodyFields) lifted.2⟩
  next =>
    intro childCost lookupCost st out symbol arguments environment function result events before after
      dispatch lookup child ih coherent
    have lifted:=ih coherent
    exact ⟨lifted.1,.resolve dispatch lookup lifted.2⟩
  next =>
    intro st symbol arguments environment p tail q rest names dispatch first second coherent
    exact ⟨coherent,.eq dispatch (fetch (names:=names) coherent first) (fetch (names:=names) coherent second)⟩
  next =>
    intro st symbol arguments environment p tail q rest names dispatch first second coherent
    exact ⟨coherent,.cons dispatch (fetch (names:=names) coherent first) (fetch (names:=names) coherent second)⟩
  next =>
    intro st symbol arguments environment p rest names dispatch first coherent
    exact ⟨coherent,.atom dispatch (fetch (names:=names) coherent first)⟩
  next =>
    intro st symbol arguments environment p rest x y names dispatch first second coherent
    exact ⟨coherent,.car dispatch (fetch (names:=names) coherent first) (fetch (names:=names) coherent second)⟩
  next =>
    intro st symbol arguments environment p rest x y names dispatch first second coherent
    exact ⟨coherent,.cdr dispatch (fetch (names:=names) coherent first) (fetch (names:=names) coherent second)⟩
  next =>
    intro primitiveCost st out symbol arguments environment p rest result events before after dispatch fetched primitive coherent
    have lifted:=read $stable primitive
    exact ⟨lifted.1,.read dispatch (fetch (names:=before) coherent fetched) lifted.2⟩
  next =>
    intro primitiveCost st out symbol arguments environment p rest result events before after dispatch fetched primitive coherent
    have lifted:=print $stable primitive coherent
    exact ⟨lifted.1,.print dispatch (fetch (names:=before) coherent fetched) lifted.2⟩
))

/-- Lift every original named Eval source constructor into the actual raw
    record-field semantics, preserving the same metadata predicate, literal
    heap, pointers, PRINT aliases, either original GC order, costs and events.
    The metadata stability and initial partial-view coherence duties are explicit;
    no machine run, source certificate or closure is assumed. -/
theorem eval {metadata : PrimitiveSourceMetadata} (stable : StableMetadata metadata)
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat} {before after : SourceNames}
    (source : RecordNamedEvalCost metadata st expression environment out result events cost before after)
    (coherent : st.atomicFields=AssemblyReader.recordAtomicFields before.records) :
    out.atomicFields=AssemblyReader.recordAtomicFields after.records ∧
    RawRecordNamedEvalCost metadata (state before st) expression environment (state after out)
      result events cost before after := by
  refine RecordNamedEvalCost.rec
    (motive_1:=fun st expression environment out result events cost before after _=>
      st.atomicFields=AssemblyReader.recordAtomicFields before.records →
      out.atomicFields=AssemblyReader.recordAtomicFields after.records ∧
      RawRecordNamedEvalCost metadata (state before st) expression environment (state after out)
        result events cost before after)
    (motive_2:=fun st arguments environment out result events cost before after _=>
      st.atomicFields=AssemblyReader.recordAtomicFields before.records →
      out.atomicFields=AssemblyReader.recordAtomicFields after.records ∧
      RawRecordNamedEvlisCost metadata (state before st) arguments environment (state after out)
        result events cost before after)
    (motive_3:=fun st clauses environment out result events cost before after _=>
      st.atomicFields=AssemblyReader.recordAtomicFields before.records →
      out.atomicFields=AssemblyReader.recordAtomicFields after.records ∧
      RawRecordNamedEvconCost metadata (state before st) clauses environment (state after out)
        result events cost before after)
    (motive_4:=fun st function arguments environment out result events cost before after _=>
      st.atomicFields=AssemblyReader.recordAtomicFields before.records →
      out.atomicFields=AssemblyReader.recordAtomicFields after.records ∧
      RawRecordNamedApplyCost metadata (state before st) function arguments environment (state after out)
        result events cost before after)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source coherent
  field_lift_branches stable

/-- Lift every original named Evlis source constructor into the actual raw
    record-field semantics, preserving the same metadata predicate, literal
    heap, pointers, PRINT aliases, either original GC order, costs and events.
    The metadata stability and initial partial-view coherence duties are explicit;
    no machine run, source certificate or closure is assumed. -/
theorem evlis {metadata : PrimitiveSourceMetadata} (stable : StableMetadata metadata)
    {st out : AssemblyLisp.EvalState} {arguments environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat} {before after : SourceNames}
    (source : RecordNamedEvlisCost metadata st arguments environment out result events cost before after)
    (coherent : st.atomicFields=AssemblyReader.recordAtomicFields before.records) :
    out.atomicFields=AssemblyReader.recordAtomicFields after.records ∧
    RawRecordNamedEvlisCost metadata (state before st) arguments environment (state after out)
      result events cost before after := by
  refine RecordNamedEvlisCost.rec
    (motive_1:=fun st expression environment out result events cost before after _=>
      st.atomicFields=AssemblyReader.recordAtomicFields before.records →
      out.atomicFields=AssemblyReader.recordAtomicFields after.records ∧
      RawRecordNamedEvalCost metadata (state before st) expression environment (state after out)
        result events cost before after)
    (motive_2:=fun st arguments environment out result events cost before after _=>
      st.atomicFields=AssemblyReader.recordAtomicFields before.records →
      out.atomicFields=AssemblyReader.recordAtomicFields after.records ∧
      RawRecordNamedEvlisCost metadata (state before st) arguments environment (state after out)
        result events cost before after)
    (motive_3:=fun st clauses environment out result events cost before after _=>
      st.atomicFields=AssemblyReader.recordAtomicFields before.records →
      out.atomicFields=AssemblyReader.recordAtomicFields after.records ∧
      RawRecordNamedEvconCost metadata (state before st) clauses environment (state after out)
        result events cost before after)
    (motive_4:=fun st function arguments environment out result events cost before after _=>
      st.atomicFields=AssemblyReader.recordAtomicFields before.records →
      out.atomicFields=AssemblyReader.recordAtomicFields after.records ∧
      RawRecordNamedApplyCost metadata (state before st) function arguments environment (state after out)
        result events cost before after)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source coherent
  field_lift_branches stable

/-- Lift every original named Evcon source constructor into the actual raw
    record-field semantics, preserving the same metadata predicate, literal
    heap, pointers, PRINT aliases, either original GC order, costs and events.
    The metadata stability and initial partial-view coherence duties are explicit;
    no machine run, source certificate or closure is assumed. -/
theorem evcon {metadata : PrimitiveSourceMetadata} (stable : StableMetadata metadata)
    {st out : AssemblyLisp.EvalState} {clauses environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat} {before after : SourceNames}
    (source : RecordNamedEvconCost metadata st clauses environment out result events cost before after)
    (coherent : st.atomicFields=AssemblyReader.recordAtomicFields before.records) :
    out.atomicFields=AssemblyReader.recordAtomicFields after.records ∧
    RawRecordNamedEvconCost metadata (state before st) clauses environment (state after out)
      result events cost before after := by
  refine RecordNamedEvconCost.rec
    (motive_1:=fun st expression environment out result events cost before after _=>
      st.atomicFields=AssemblyReader.recordAtomicFields before.records →
      out.atomicFields=AssemblyReader.recordAtomicFields after.records ∧
      RawRecordNamedEvalCost metadata (state before st) expression environment (state after out)
        result events cost before after)
    (motive_2:=fun st arguments environment out result events cost before after _=>
      st.atomicFields=AssemblyReader.recordAtomicFields before.records →
      out.atomicFields=AssemblyReader.recordAtomicFields after.records ∧
      RawRecordNamedEvlisCost metadata (state before st) arguments environment (state after out)
        result events cost before after)
    (motive_3:=fun st clauses environment out result events cost before after _=>
      st.atomicFields=AssemblyReader.recordAtomicFields before.records →
      out.atomicFields=AssemblyReader.recordAtomicFields after.records ∧
      RawRecordNamedEvconCost metadata (state before st) clauses environment (state after out)
        result events cost before after)
    (motive_4:=fun st function arguments environment out result events cost before after _=>
      st.atomicFields=AssemblyReader.recordAtomicFields before.records →
      out.atomicFields=AssemblyReader.recordAtomicFields after.records ∧
      RawRecordNamedApplyCost metadata (state before st) function arguments environment (state after out)
        result events cost before after)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source coherent
  field_lift_branches stable

/-- Lift every original named Apply source constructor into the actual raw
    record-field semantics, preserving the same metadata predicate, literal
    heap, pointers, PRINT aliases, either original GC order, costs and events.
    The metadata stability and initial partial-view coherence duties are explicit;
    no machine run, source certificate or closure is assumed. -/
theorem apply {metadata : PrimitiveSourceMetadata} (stable : StableMetadata metadata)
    {st out : AssemblyLisp.EvalState} {function arguments environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat} {before after : SourceNames}
    (source : RecordNamedApplyCost metadata st function arguments environment out result events cost before after)
    (coherent : st.atomicFields=AssemblyReader.recordAtomicFields before.records) :
    out.atomicFields=AssemblyReader.recordAtomicFields after.records ∧
    RawRecordNamedApplyCost metadata (state before st) function arguments environment (state after out)
      result events cost before after := by
  refine RecordNamedApplyCost.rec
    (motive_1:=fun st expression environment out result events cost before after _=>
      st.atomicFields=AssemblyReader.recordAtomicFields before.records →
      out.atomicFields=AssemblyReader.recordAtomicFields after.records ∧
      RawRecordNamedEvalCost metadata (state before st) expression environment (state after out)
        result events cost before after)
    (motive_2:=fun st arguments environment out result events cost before after _=>
      st.atomicFields=AssemblyReader.recordAtomicFields before.records →
      out.atomicFields=AssemblyReader.recordAtomicFields after.records ∧
      RawRecordNamedEvlisCost metadata (state before st) arguments environment (state after out)
        result events cost before after)
    (motive_3:=fun st clauses environment out result events cost before after _=>
      st.atomicFields=AssemblyReader.recordAtomicFields before.records →
      out.atomicFields=AssemblyReader.recordAtomicFields after.records ∧
      RawRecordNamedEvconCost metadata (state before st) clauses environment (state after out)
        result events cost before after)
    (motive_4:=fun st function arguments environment out result events cost before after _=>
      st.atomicFields=AssemblyReader.recordAtomicFields before.records →
      out.atomicFields=AssemblyReader.recordAtomicFields after.records ∧
      RawRecordNamedApplyCost metadata (state before st) function arguments environment (state after out)
        result events cost before after)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source coherent
  field_lift_branches stable

end SectorLisp.WasmBridge.FieldLift
#print axioms SectorLisp.WasmBridge.FieldLift.eval
#print axioms SectorLisp.WasmBridge.FieldLift.evlis
#print axioms SectorLisp.WasmBridge.FieldLift.evcon
#print axioms SectorLisp.WasmBridge.FieldLift.apply
