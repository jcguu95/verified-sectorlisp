import SectorLispWasm.RepairedRawHeapGrowth

namespace SectorLisp.WasmBridge

/-- Expose the same source heap bound at every recursive Evlis entry. -/
theorem raw_record_named_evlis_heap_growth {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {arguments environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat} {before after : SourceNames}
    (source : RawRecordNamedEvlisCost metadata st arguments environment out result events cost before after) :
    RecordHeapGrowth st out cost := by
  refine RawRecordNamedEvlisCost.rec
    (motive_1:=fun _ _ _ _ _ _ _ _ _ _=>True)
    (motive_2:=fun st _ _ out _ _ cost _ _ _=>RecordHeapGrowth st out cost)
    (motive_3:=fun _ _ _ _ _ _ _ _ _ _=>True)
    (motive_4:=fun _ _ _ _ _ _ _ _ _ _ _=>True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  all_goals try (intros;exact True.intro)
  · intro st environment names;constructor <;> omega
  · intro firstCost secondCost st st1 st2 arguments expression savedTail environment value values
      ev1 ev2 before middle after nonempty fetched first second ihFirst ihSecond
    have head := raw_record_named_eval_heap_growth first
    unfold RecordHeapGrowth at *
    dsimp only [AssemblyLisp.alloc,Lisp.alloc]
    constructor <;> omega

/-- Expose the source heap bound for both selected and skipped Evcon paths. -/
theorem raw_record_named_evcon_heap_growth {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {clauses environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat} {before after : SourceNames}
    (source : RawRecordNamedEvconCost metadata st clauses environment out result events cost before after) :
    RecordHeapGrowth st out cost := by
  refine RawRecordNamedEvconCost.rec
    (motive_1:=fun _ _ _ _ _ _ _ _ _ _=>True)
    (motive_2:=fun _ _ _ _ _ _ _ _ _ _=>True)
    (motive_3:=fun st _ _ out _ _ cost _ _ _=>RecordHeapGrowth st out cost)
    (motive_4:=fun _ _ _ _ _ _ _ _ _ _ _=>True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  all_goals try (intros;exact True.intro)
  · intro firstCost secondCost st st1 st2 clauses clause rest test payload environment predicate
      currentClause currentRest ignored bodyTail body bodyRest result ev1 ev2 before middle after
      clausesFields clauseFields first nonzero currentFields currentClauseFields bodyFields second ihFirst ihSecond
    have head := raw_record_named_eval_heap_growth first
    have tail := raw_record_named_eval_heap_growth second
    unfold RecordHeapGrowth at *;constructor <;> omega
  · intro firstCost secondCost st st1 st2 clauses clause rest test payload environment ignored tail
      result ev1 ev2 before middle after clausesFields clauseFields first currentFields second ihFirst ihSecond
    have head := raw_record_named_eval_heap_growth first
    unfold RecordHeapGrowth at *;constructor <;> omega

/-- Expose the source heap bound at anonymous/resolve and every builtin Apply
entry, including corrected READ and the original raw PRINT result. -/
theorem raw_record_named_apply_heap_growth {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {function arguments environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat} {before after : SourceNames}
    (source : RawRecordNamedApplyCost metadata st function arguments environment out result events cost before after) :
    RecordHeapGrowth st out cost := by
  refine RawRecordNamedApplyCost.rec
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
    have body := raw_record_named_eval_heap_growth child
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
    have growth := raw_record_named_read_heap_growth primitive
    unfold RecordHeapGrowth;constructor <;> omega
  · intro primitiveCost st out symbol arguments environment p rest result events before after dispatch fetched primitive
    have original := print_builtin_cost_erases browserPrintContext before.spelling primitive.2.2
    have frame := (AssemblyPrinter.print_builtin_frame original).1
    unfold RecordHeapGrowth;rw [frame];constructor <;> omega

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.raw_record_named_evlis_heap_growth
#print axioms SectorLisp.WasmBridge.raw_record_named_evcon_heap_growth
#print axioms SectorLisp.WasmBridge.raw_record_named_apply_heap_growth
