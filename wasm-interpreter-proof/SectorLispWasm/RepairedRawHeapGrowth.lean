import SectorLispWasm.RepairedRawNamedSourceProperties
import SectorLispWasm.RepairedRecordHeapGrowth

namespace SectorLisp.WasmBridge
open RepairedReader

/-- Corrected record READ keeps the same heap growth bound while refreshing
its atomic field map. Exact named reader boundaries are unchanged. -/
theorem raw_record_named_read_heap_growth {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {arguments first environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat} {before after : SourceNames}
    (source : RawRecordNamedReadCost metadata st arguments first environment out result events cost before after) :
    st.data.next ≤ out.data.next ∧ out.data.next ≤ st.data.next + cost := by
  obtain ⟨reader,final,boundary,initial,finish,old,new,parsed,read,eq⟩ := source
  have growth := read_cost_heap_growth read
  rw [eq] at finish
  rw [←finish]
  simpa only [readRawState,RepairedReader.refreshRawFields,initial] using growth

/-- All18 existing named Eval/Evlis/Evcon/Apply branches derive monotone
entry-to-return heap frontiers and a tick-bounded final frontier. Intermediate
GC may free cells above the current call's entry mark; both original orders
remain present. This is not full per-node resource/certificate existence. -/
theorem raw_record_named_eval_heap_growth {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat} {before after : SourceNames}
    (source : RawRecordNamedEvalCost metadata st expression environment out result events cost before after) :
    RecordHeapGrowth st out cost := by
  refine RawRecordNamedEvalCost.rec
    (motive_1:=fun st _ _ out _ _ cost _ _ _=>RecordHeapGrowth st out cost)
    (motive_2:=fun st _ _ out _ _ cost _ _ _=>RecordHeapGrowth st out cost)
    (motive_3:=fun st _ _ out _ _ cost _ _ _=>RecordHeapGrowth st out cost)
    (motive_4:=fun st _ _ _ out _ _ cost _ _ _=>RecordHeapGrowth st out cost)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  · intro st environment names;constructor <;> omega
  · intro lookupCost st symbol environment result names nonzero lookup;constructor <;> omega
  · intro st address arguments environment value rest names first second;constructor <;> omega
  · intro childCost st out address clauses environment result events before after first child ih
    unfold RecordHeapGrowth at *;constructor <;> omega
  · intro firstCost gcCost secondCost st st1 st2 address function arguments environment values result
      firstEvents secondEvents heap next root before middle after first notQuote notCond head tail gc ihHead ihTail
    obtain ⟨lower,upper,copy⟩ := heap_collect_copy_space gc
    change st.data.next ≤ next ∧ next ≤ st.data.next + (1+firstCost+secondCost+gcCost)
    constructor <;> omega
  · intro st environment names;constructor <;> omega
  · intro firstCost secondCost st st1 st2 arguments expression savedTail environment value values
      ev1 ev2 before middle after nonempty fetched first second ihFirst ihSecond
    unfold RecordHeapGrowth at *
    dsimp only [AssemblyLisp.alloc,Lisp.alloc]
    constructor <;> omega
  · intro firstCost secondCost st st1 st2 clauses clause rest test payload environment predicate
      currentClause currentRest ignored bodyTail body bodyRest result ev1 ev2 before middle after
      clausesFields clauseFields first nonzero currentFields currentClauseFields bodyFields second ihFirst ihSecond
    unfold RecordHeapGrowth at *;constructor <;> omega
  · intro firstCost secondCost st st1 st2 clauses clause rest test payload environment ignored tail
      result ev1 ev2 before middle after clausesFields clauseFields first currentFields second ihFirst ihSecond
    unfold RecordHeapGrowth at *;constructor <;> omega
  · intro bindingCost childCost st st1 st2 address arguments environment tag functionTail parameters savedBodyTail
      ignored bodyTail body rest extended result events before after functionFields parameterFields binding
      currentFields bodyFields child ih
    have growth := pairlis_heap_growth binding
    unfold RecordHeapGrowth at *
    dsimp only at ih
    constructor <;> omega
  · intro childCost lookupCost st out symbol arguments environment function result events before after
      dispatch lookup child ih
    unfold RecordHeapGrowth at *;constructor <;> omega
  · intro st symbol arguments environment p tail q rest names dispatch first second;constructor <;> omega
  · intro st symbol arguments environment p tail q rest names dispatch first second
    unfold RecordHeapGrowth
    dsimp only [AssemblyLisp.alloc,Lisp.alloc]
    constructor <;> omega
  · intro st symbol arguments environment p rest names dispatch first;constructor <;> omega
  · intro st symbol arguments environment p rest x y names dispatch first second;constructor <;> omega
  · intro st symbol arguments environment p rest x y names dispatch first second;constructor <;> omega
  · intro primitiveCost st out symbol arguments environment p rest result events before after dispatch fetched primitive
    have growth := raw_record_named_read_heap_growth primitive
    unfold RecordHeapGrowth;constructor <;> omega
  · intro primitiveCost st out symbol arguments environment p rest result events before after dispatch fetched primitive
    have original := print_builtin_cost_erases browserPrintContext before.spelling primitive.2.2
    have frame := (AssemblyPrinter.print_builtin_frame original).1
    unfold RecordHeapGrowth
    rw [frame]
    constructor <;> omega

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.raw_record_named_read_heap_growth
#print axioms SectorLisp.WasmBridge.raw_record_named_eval_heap_growth
