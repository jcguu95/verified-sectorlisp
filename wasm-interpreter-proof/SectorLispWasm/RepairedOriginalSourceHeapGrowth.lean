import SectorLispWasm.RepairedRecordHeapGrowth
import SectorLispWasm.NamedSourceProperties

namespace SectorLisp.WasmBridge

/-- The exact original frozen READ cost bounds its heap frontier. The
metadata witness and pure parser are retained; no field refresh is substituted. -/
theorem original_named_read_heap_growth {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {arguments first environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat} {before after : SourceNames}
    (source : NamedReadCost metadata st arguments first environment out result events cost before after) :
    RecordHeapGrowth st out cost := by
  obtain ⟨reader,final,boundary,initial,finish,old,new,read⟩ := source
  have growth := read_cost_heap_growth read
  rw [←finish]
  simpa only [RecordHeapGrowth,readRawState,initial] using growth

/-- All18 original named Eval/Evlis/Evcon/Apply branches derive monotone
entry-to-return heap frontiers and a tick-bounded final frontier. Intermediate
GC may free cells above the current call's entry mark; both original orders
remain present. This is not full per-node resource/certificate existence. -/
theorem original_named_eval_heap_growth {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat} {before after : SourceNames}
    (source : NamedEvalCost metadata st expression environment out result events cost before after) :
    RecordHeapGrowth st out cost := by
  refine NamedEvalCost.rec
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
    have growth := original_named_read_heap_growth primitive
    unfold RecordHeapGrowth at *;constructor <;> omega
  · intro primitiveCost st out symbol arguments environment p rest result events before after dispatch fetched primitive
    have original := print_builtin_cost_erases browserPrintContext before.spelling primitive.2.2
    have frame := (AssemblyPrinter.print_builtin_frame original).1
    unfold RecordHeapGrowth
    rw [frame]
    constructor <;> omega


/-- Expose the same source heap bound at every recursive Evlis entry. -/
theorem original_named_evlis_heap_growth {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {arguments environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat} {before after : SourceNames}
    (source : NamedEvlisCost metadata st arguments environment out result events cost before after) :
    RecordHeapGrowth st out cost := by
  refine NamedEvlisCost.rec
    (motive_1:=fun _ _ _ _ _ _ _ _ _ _=>True)
    (motive_2:=fun st _ _ out _ _ cost _ _ _=>RecordHeapGrowth st out cost)
    (motive_3:=fun _ _ _ _ _ _ _ _ _ _=>True)
    (motive_4:=fun _ _ _ _ _ _ _ _ _ _ _=>True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  all_goals try (intros;exact True.intro)
  · intro st environment names;constructor <;> omega
  · intro firstCost secondCost st st1 st2 arguments expression savedTail environment value values
      ev1 ev2 before middle after nonempty fetched first second ihFirst ihSecond
    have head := original_named_eval_heap_growth first
    unfold RecordHeapGrowth at *
    dsimp only [AssemblyLisp.alloc,Lisp.alloc]
    constructor <;> omega

/-- Expose the source heap bound for both selected and skipped Evcon paths. -/
theorem original_named_evcon_heap_growth {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {clauses environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat} {before after : SourceNames}
    (source : NamedEvconCost metadata st clauses environment out result events cost before after) :
    RecordHeapGrowth st out cost := by
  refine NamedEvconCost.rec
    (motive_1:=fun _ _ _ _ _ _ _ _ _ _=>True)
    (motive_2:=fun _ _ _ _ _ _ _ _ _ _=>True)
    (motive_3:=fun st _ _ out _ _ cost _ _ _=>RecordHeapGrowth st out cost)
    (motive_4:=fun _ _ _ _ _ _ _ _ _ _ _=>True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  all_goals try (intros;exact True.intro)
  · intro firstCost secondCost st st1 st2 clauses clause rest test payload environment predicate
      currentClause currentRest ignored bodyTail body bodyRest result ev1 ev2 before middle after
      clausesFields clauseFields first nonzero currentFields currentClauseFields bodyFields second ihFirst ihSecond
    have head := original_named_eval_heap_growth first
    have tail := original_named_eval_heap_growth second
    unfold RecordHeapGrowth at *;constructor <;> omega
  · intro firstCost secondCost st st1 st2 clauses clause rest test payload environment ignored tail
      result ev1 ev2 before middle after clausesFields clauseFields first currentFields second ihFirst ihSecond
    have head := original_named_eval_heap_growth first
    unfold RecordHeapGrowth at *;constructor <;> omega

/-- Expose the source heap bound at anonymous/resolve and every builtin Apply
entry, including original frozen READ and the original raw PRINT result. -/
theorem original_named_apply_heap_growth {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {function arguments environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat} {before after : SourceNames}
    (source : NamedApplyCost metadata st function arguments environment out result events cost before after) :
    RecordHeapGrowth st out cost := by
  refine NamedApplyCost.rec
    (motive_1:=fun _ _ _ _ _ _ _ _ _ _=>True)
    (motive_2:=fun _ _ _ _ _ _ _ _ _ _=>True)
    (motive_3:=fun _ _ _ _ _ _ _ _ _ _=>True)
    (motive_4:=fun st _ _ _ out _ _ cost _ _ _=>RecordHeapGrowth st out cost)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  all_goals try (intros;exact True.intro)
  · intro bindingCost childCost st st1 st2 address arguments environment tag functionTail parameters savedBodyTail
      ignored bodyTail body rest extended result events before after functionFields parameterFields binding
      currentFields bodyFields child ih
    have growth := pairlis_heap_growth binding
    have body := original_named_eval_heap_growth child
    unfold RecordHeapGrowth at *;dsimp only at body
    constructor <;> omega
  · intro childCost lookupCost st out symbol arguments environment function result events before after
      dispatch lookup child ih
    unfold RecordHeapGrowth at *;constructor <;> omega
  · intro st symbol arguments environment p tail q rest names dispatch first second;constructor <;> omega
  · intro st symbol arguments environment p tail q rest names dispatch first second
    unfold RecordHeapGrowth;dsimp only [AssemblyLisp.alloc,Lisp.alloc]
    constructor <;> omega
  · intro st symbol arguments environment p rest names dispatch first;constructor <;> omega
  · intro st symbol arguments environment p rest x y names dispatch first second;constructor <;> omega
  · intro st symbol arguments environment p rest x y names dispatch first second;constructor <;> omega
  · intro primitiveCost st out symbol arguments environment p rest result events before after dispatch fetched primitive
    have growth := original_named_read_heap_growth primitive
    unfold RecordHeapGrowth at *;constructor <;> omega
  · intro primitiveCost st out symbol arguments environment p rest result events before after dispatch fetched primitive
    have original := print_builtin_cost_erases browserPrintContext before.spelling primitive.2.2
    have frame := (AssemblyPrinter.print_builtin_frame original).1
    unfold RecordHeapGrowth;rw [frame];constructor <;> omega


end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.original_named_read_heap_growth
#print axioms SectorLisp.WasmBridge.original_named_eval_heap_growth
#print axioms SectorLisp.WasmBridge.original_named_evlis_heap_growth
#print axioms SectorLisp.WasmBridge.original_named_evcon_heap_growth
#print axioms SectorLisp.WasmBridge.original_named_apply_heap_growth
