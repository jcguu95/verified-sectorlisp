import SectorLispWasm.NamedApplyRead
import SectorLispWasm.RepairedRawPrimitiveCost

namespace SectorLisp.WasmBridge
open RepairedReader

/-- A SOURCE READ witness records its exact before/after name boundaries. Its
existing metadata predicate is retained; no machine execution is a premise. -/
def RawRecordNamedReadCost (metadata : PrimitiveSourceMetadata)
    (st : AssemblyLisp.EvalState) (arguments first environment : Ptr) (out : AssemblyLisp.EvalState)
    (result : Ptr) (events : List X86.BiosEvent) (cost : Nat) (before after : SourceNames) : Prop :=
  ∃ reader final, metadata.readerBoundary st reader ∧ reader.eval=st ∧ final.eval=out ∧
    SourceNames.ofReader reader=before ∧ SourceNames.ofReader final=after ∧
    ReadRawFieldsCost browserReaderContext (readRawState reader) final result events cost

/-- SOURCE PRINT uses the spelling of its current SOURCE name boundary and leaves
that boundary unchanged. The existing metadata predicate remains explicit. -/
def RawRecordNamedPrintCost (metadata : PrimitiveSourceMetadata)
    (st : AssemblyLisp.EvalState) (arguments first environment : Ptr) (out : AssemblyLisp.EvalState)
    (result : Ptr) (events : List X86.BiosEvent) (cost : Nat) (before after : SourceNames) : Prop :=
  after=before ∧ metadata.printerNames st before.spelling ∧
    PrintBuiltinCost browserPrintContext before.spelling st arguments first environment out result events cost

/-- Forgetting the name boundaries preserves the EXACT original primitive costs. -/
theorem raw_record_named_read_cost_erases {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {arguments first environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat} {before after : SourceNames}
    (source : RawRecordNamedReadCost metadata st arguments first environment out result events cost before after) :
    (rawPrimitiveCosts metadata).read st arguments first environment out result events cost := by
  obtain ⟨reader,final,boundary,initial,finish,_,_,read⟩:=source
  exact ⟨reader,final,boundary,initial,finish,read⟩

theorem raw_record_named_print_cost_erases {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {arguments first environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat} {before after : SourceNames}
    (source : RawRecordNamedPrintCost metadata st arguments first environment out result events cost before after) :
    (rawPrimitiveCosts metadata).print st arguments first environment out result events cost :=
  ⟨before.spelling,source.2.1,source.2.2⟩

/-- Every concrete named READ extends its SOURCE boundary, through all nested readers. -/
theorem raw_record_named_read_cost_extension {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {arguments first environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat} {before after : SourceNames}
    (source : RawRecordNamedReadCost metadata st arguments first environment out result events cost before after) :
    SourceNamesExtension before after := by
  obtain ⟨reader,final,boundary,initial,finish,old,new,read⟩:=source
  rw [←old,←new]
  obtain ⟨parsed,read,eq⟩:=read
  subst final
  simpa only [SourceNames.ofReader,RepairedReader.refreshRawFields,readRawState] using read_cost_names_extension browserReaderContext read

theorem raw_record_named_print_cost_extension {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {arguments first environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat} {before after : SourceNames}
    (source : RawRecordNamedPrintCost metadata st arguments first environment out result events cost before after) :
    SourceNamesExtension before after := by
  rw [source.1]
  exact SourceNamesExtension.refl before

/- ALL18 source constructors with corrected READ, annotated only with SOURCE name boundaries.
Child boundaries are shared in execution order. Saved tails, current-state refetch,
Pairlis state updates, mixed GC choices, exact costs/results/events are unchanged.
These annotations do NOT assert every arbitrary original existential metadata choice
has a coherent annotation from the actual initialized boundary. That is a separate
completeness/initialization duty; neither erasure nor extension proves it. -/
mutual
  inductive RawRecordNamedEvalCost (metadata : PrimitiveSourceMetadata) :
      AssemblyLisp.EvalState → Ptr → Ptr → AssemblyLisp.EvalState → Ptr → List X86.BiosEvent → Nat →
      SourceNames → SourceNames → Prop where
    | nil (st environment names) : RawRecordNamedEvalCost metadata st (.atom 0) environment st (.atom 0) [] 1 names names
    | symbol {lookupCost : Nat} {st symbol environment result names} : symbol≠0 →
        AssocCost st.data.heap (.atom symbol) environment result lookupCost →
        RawRecordNamedEvalCost metadata st (.atom symbol) environment st result [] (1+lookupCost) names names
    | quoted {st address arguments environment value rest names} :
        AssemblyLisp.fetch st (.cell address)=some (.atom 12,arguments) →
        AssemblyLisp.fetch st arguments=some (value,rest) →
        RawRecordNamedEvalCost metadata st (.cell address) environment st value [] 1 names names
    | conditional {childCost : Nat} {st out address clauses environment result events before after} :
        AssemblyLisp.fetch st (.cell address)=some (.atom 18,clauses) →
        RawRecordNamedEvconCost metadata st clauses environment out result events childCost before after →
        RawRecordNamedEvalCost metadata st (.cell address) environment out result events (1+childCost) before after
    | application {firstCost gcCost secondCost : Nat} {st st1 st2 address function arguments environment values result
        firstEvents secondEvents heap next root before middle after} :
        AssemblyLisp.fetch st (.cell address)=some (function,arguments) → function≠.atom 12 → function≠.atom 18 →
        RawRecordNamedEvlisCost metadata st arguments environment st1 values firstEvents firstCost before middle →
        RawRecordNamedApplyCost metadata st1 function values environment st2 result secondEvents secondCost middle after →
        HeapCollectCost st.data.next st2.data.heap st2.data.next result heap next root gcCost →
        RawRecordNamedEvalCost metadata st (.cell address) environment (AssemblyLisp.collect st2 heap next) root
          (firstEvents++secondEvents) (1+firstCost+secondCost+gcCost) before after

  inductive RawRecordNamedEvlisCost (metadata : PrimitiveSourceMetadata) :
      AssemblyLisp.EvalState → Ptr → Ptr → AssemblyLisp.EvalState → Ptr → List X86.BiosEvent → Nat →
      SourceNames → SourceNames → Prop where
    | nil (st environment names) : RawRecordNamedEvlisCost metadata st (.atom 0) environment st (.atom 0) [] 1 names names
    | cons {firstCost secondCost : Nat} {st st1 st2 arguments expression savedTail environment value values ev1 ev2 before middle after} :
        arguments≠.atom 0 → AssemblyLisp.fetch st arguments=some (expression,savedTail) →
        RawRecordNamedEvalCost metadata st expression environment st1 value ev1 firstCost before middle →
        RawRecordNamedEvlisCost metadata st1 savedTail environment st2 values ev2 secondCost middle after →
        RawRecordNamedEvlisCost metadata st arguments environment (AssemblyLisp.alloc st2 value values)
          (.cell st2.data.next) (ev1++ev2) (2+firstCost+secondCost) before after

  inductive RawRecordNamedEvconCost (metadata : PrimitiveSourceMetadata) :
      AssemblyLisp.EvalState → Ptr → Ptr → AssemblyLisp.EvalState → Ptr → List X86.BiosEvent → Nat →
      SourceNames → SourceNames → Prop where
    | selected {firstCost secondCost : Nat} {st st1 st2 clauses clause rest test payload environment predicate
        currentClause currentRest ignored bodyTail body bodyRest result ev1 ev2 before middle after} :
        AssemblyLisp.fetch st clauses=some (clause,rest) → AssemblyLisp.fetch st clause=some (test,payload) →
        RawRecordNamedEvalCost metadata st test environment st1 predicate ev1 firstCost before middle → predicate≠.atom 0 →
        AssemblyLisp.fetch st1 clauses=some (currentClause,currentRest) →
        AssemblyLisp.fetch st1 currentClause=some (ignored,bodyTail) → AssemblyLisp.fetch st1 bodyTail=some (body,bodyRest) →
        RawRecordNamedEvalCost metadata st1 body environment st2 result ev2 secondCost middle after →
        RawRecordNamedEvconCost metadata st clauses environment st2 result (ev1++ev2) (1+firstCost+secondCost) before after
    | skipped {firstCost secondCost : Nat} {st st1 st2 clauses clause rest test payload environment ignored tail result ev1 ev2 before middle after} :
        AssemblyLisp.fetch st clauses=some (clause,rest) → AssemblyLisp.fetch st clause=some (test,payload) →
        RawRecordNamedEvalCost metadata st test environment st1 (.atom 0) ev1 firstCost before middle →
        AssemblyLisp.fetch st1 clauses=some (ignored,tail) →
        RawRecordNamedEvconCost metadata st1 tail environment st2 result ev2 secondCost middle after →
        RawRecordNamedEvconCost metadata st clauses environment st2 result (ev1++ev2) (1+firstCost+secondCost) before after

  inductive RawRecordNamedApplyCost (metadata : PrimitiveSourceMetadata) :
      AssemblyLisp.EvalState → Ptr → Ptr → Ptr → AssemblyLisp.EvalState → Ptr → List X86.BiosEvent → Nat →
      SourceNames → SourceNames → Prop where
    | anonymous {bindingCost childCost : Nat} {st st1 st2 address arguments environment tag functionTail parameters savedBodyTail
        ignored bodyTail body rest extended result events before after} :
        AssemblyLisp.fetch st (.cell address)=some (tag,functionTail) →
        AssemblyLisp.fetch st functionTail=some (parameters,savedBodyTail) →
        PairlisCost st.data parameters arguments environment st1 extended bindingCost →
        AssemblyLisp.fetch {st with data:=st1} functionTail=some (ignored,bodyTail) →
        AssemblyLisp.fetch {st with data:=st1} bodyTail=some (body,rest) →
        RawRecordNamedEvalCost metadata {st with data:=st1} body extended st2 result events childCost before after →
        RawRecordNamedApplyCost metadata st (.cell address) arguments environment st2 result events (1+bindingCost+childCost) before after
    | resolve {childCost lookupCost : Nat} {st out symbol arguments environment function result events before after} :
        AssemblyLisp.builtinKind symbol=.resolve → AssocCost st.data.heap (.atom symbol) environment function lookupCost →
        RawRecordNamedApplyCost metadata st function arguments environment out result events childCost before after →
        RawRecordNamedApplyCost metadata st (.atom symbol) arguments environment out result events (1+lookupCost+childCost) before after
    | eq {st symbol arguments environment p tail q rest names} : AssemblyLisp.builtinKind symbol=.eq →
        AssemblyLisp.fetch st arguments=some (p,tail) → AssemblyLisp.fetch st tail=some (q,rest) →
        RawRecordNamedApplyCost metadata st (.atom symbol) arguments environment st (AssemblyLisp.eqResult p q) [] 1 names names
    | cons {st symbol arguments environment p tail q rest names} : AssemblyLisp.builtinKind symbol=.cons →
        AssemblyLisp.fetch st arguments=some (p,tail) → AssemblyLisp.fetch st tail=some (q,rest) →
        RawRecordNamedApplyCost metadata st (.atom symbol) arguments environment (AssemblyLisp.alloc st p q) (.cell st.data.next) [] 2 names names
    | atom {st symbol arguments environment p rest names} : AssemblyLisp.builtinKind symbol=.atom →
        AssemblyLisp.fetch st arguments=some (p,rest) →
        RawRecordNamedApplyCost metadata st (.atom symbol) arguments environment st (AssemblyLisp.atomResult p) [] 1 names names
    | car {st symbol arguments environment p rest x y names} : AssemblyLisp.builtinKind symbol=.car →
        AssemblyLisp.fetch st arguments=some (p,rest) → AssemblyLisp.fetch st p=some (x,y) →
        RawRecordNamedApplyCost metadata st (.atom symbol) arguments environment st x [] 1 names names
    | cdr {st symbol arguments environment p rest x y names} : AssemblyLisp.builtinKind symbol=.cdr →
        AssemblyLisp.fetch st arguments=some (p,rest) → AssemblyLisp.fetch st p=some (x,y) →
        RawRecordNamedApplyCost metadata st (.atom symbol) arguments environment st y [] 1 names names
    | read {primitiveCost : Nat} {st out symbol arguments environment p rest result events before after} :
        AssemblyLisp.builtinKind symbol=.read → AssemblyLisp.fetch st arguments=some (p,rest) →
        RawRecordNamedReadCost metadata st arguments p environment out result events primitiveCost before after →
        RawRecordNamedApplyCost metadata st (.atom symbol) arguments environment out result events (1+primitiveCost) before after
    | print {primitiveCost : Nat} {st out symbol arguments environment p rest result events before after} :
        AssemblyLisp.builtinKind symbol=.print → AssemblyLisp.fetch st arguments=some (p,rest) →
        RawRecordNamedPrintCost metadata st arguments p environment out result events primitiveCost before after →
        RawRecordNamedApplyCost metadata st (.atom symbol) arguments environment out result events (1+primitiveCost) before after
end

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.raw_record_named_read_cost_erases
#print axioms SectorLisp.WasmBridge.raw_record_named_print_cost_erases
#print axioms SectorLisp.WasmBridge.raw_record_named_read_cost_extension
#print axioms SectorLisp.WasmBridge.raw_record_named_print_cost_extension
