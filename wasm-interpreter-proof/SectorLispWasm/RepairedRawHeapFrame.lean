import SectorLispWasm.RepairedRawCallHeapGrowth
import SectorLispWasm.RepairedRawGcHeapCorrespondence

namespace SectorLisp.WasmBridge
open RepairedReader RawGcBoundary

/-- Compose actual prefix frames across monotone call entry frontiers. -/
theorem raw_old_agree_trans {first middle last : Heap} {mark limit : Nat}
    (head : OldAgree first middle mark) (tail : OldAgree middle last limit) (bound : mark≤limit) :
    OldAgree first last mark := by
  intro address old
  exact (tail address (by omega)).trans (head address old)

/-- CONS preserves the complete prefix, regardless of its stored raw fields. -/
theorem raw_alloc_old_agree (st : AssemblyLisp.EvalState) (p q : Ptr) :
    OldAgree st.data.heap (AssemblyLisp.alloc st p q).data.heap st.data.next := by
  intro address old
  simp only [AssemblyLisp.alloc,Lisp.alloc,write,ite_eq_right (show address≠st.data.next by omega)]

/-- Every finite reader cost derivation preserves its initial heap prefix.
    This derives both frontier growth and the frame from the reader constructors. -/
theorem raw_read_cost_old_agree {context : AssemblyReader.ReaderContext}
    {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    (source : ReadCost context st out value events cost) :
    st.eval.data.next≤out.eval.data.next ∧ OldAgree st.eval.data.heap out.eval.data.heap st.eval.data.next := by
  refine ReadCost.rec
    (motive_1:=fun st out _ _ _ _=>st.eval.data.next≤out.eval.data.next ∧ OldAgree st.eval.data.heap out.eval.data.heap st.eval.data.next)
    (motive_2:=fun _ st out _ _ _ _=>st.eval.data.next≤out.eval.data.next ∧ OldAgree st.eval.data.heap out.eval.data.heap st.eval.data.next)
    (motive_3:=fun st out _ _ _ _=>st.eval.data.next≤out.eval.data.next ∧ OldAgree st.eval.data.heap out.eval.data.heap st.eval.data.next)
    ?_ ?_ ?_ ?_ ?_ source
  · intro st result out value events cost scanned child ih
    exact ih
  · intro st token notOpening nonempty
    exact ⟨Nat.le_refl _,fun _ _=>rfl⟩
  · intro st out value events cost child ih
    exact ih
  · intro st result scanned closing
    exact ⟨Nat.le_refl _,fun _ _=>rfl⟩
  · intro st result headState tailState head tail headEvents tailEvents headCost tailCost
      scanned notClosing first second ihFirst ihSecond
    have kept:=raw_old_agree_trans ihFirst.2 ihSecond.2 ihFirst.1
    have growth : st.eval.data.next≤tailState.eval.data.next := Nat.le_trans ihFirst.1 ihSecond.1
    exact ⟨Nat.le_trans growth (Nat.le_succ _),
      raw_old_agree_trans kept (raw_alloc_old_agree tailState.eval head tail) growth⟩

/-- Corrected READ derives exact old-heap agreement from its actual finite
    reader rules. Refreshing the raw atomic view does not change heap cells. -/
theorem raw_record_named_read_old_agree {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {arguments first environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat} {before after : SourceNames}
    (source : RawRecordNamedReadCost metadata st arguments first environment out result events cost before after) :
    OldAgree st.data.heap out.data.heap st.data.next := by
  obtain ⟨reader,final,boundary,initial,finish,old,new,parsed,read,eq⟩:=source
  have frame := (raw_read_cost_old_agree read).2
  rw [eq] at finish
  rw [←finish]
  simpa only [readRawState,refreshRawFields,initial] using frame

macro "raw_heap_frame_branches" : tactic => `(tactic| (
  next =>
    intro st environment names;exact fun _ _=>rfl
  next =>
    intro lookupCost st symbol environment result names nonzero lookup;exact fun _ _=>rfl
  next =>
    intro st address arguments environment value rest names first second;exact fun _ _=>rfl
  next =>
    intro childCost st out address clauses environment result events before after first child ih
    exact ih
  next =>
    intro firstCost gcCost secondCost st st1 st2 address function arguments environment values result
      firstEvents secondEvents heap next root before middle after first notQuote notCond head tail gc ihHead ihTail
    have kept:=raw_old_agree_trans ihHead ihTail (raw_record_named_evlis_heap_growth head).1
    have order : st.data.next≤st2.data.next := Nat.le_trans
      (raw_record_named_evlis_heap_growth head).1 (raw_record_named_apply_heap_growth tail).1
    have collected:=heap_collect_old_agree (heap_collect_cost_erases gc) order
    exact raw_old_agree_trans kept collected (Nat.le_refl _)
  next =>
    intro st environment names;exact fun _ _=>rfl
  next =>
    intro firstCost secondCost st st1 st2 arguments expression savedTail environment value values
      ev1 ev2 before middle after nonempty fetched first second ihFirst ihSecond
    have kept:=raw_old_agree_trans ihFirst ihSecond (raw_record_named_eval_heap_growth first).1
    have growth : st.data.next≤st2.data.next := Nat.le_trans
      (raw_record_named_eval_heap_growth first).1 (raw_record_named_evlis_heap_growth second).1
    exact raw_old_agree_trans kept (raw_alloc_old_agree st2 value values) growth
  next =>
    intro firstCost secondCost st st1 st2 clauses clause rest test payload environment predicate
      currentClause currentRest ignored bodyTail body bodyRest result ev1 ev2 before middle after
      clausesFields clauseFields first nonzero currentFields currentClauseFields bodyFields second ihFirst ihSecond
    exact raw_old_agree_trans ihFirst ihSecond (raw_record_named_eval_heap_growth first).1
  next =>
    intro firstCost secondCost st st1 st2 clauses clause rest test payload environment ignored tail
      result ev1 ev2 before middle after clausesFields clauseFields first currentFields second ihFirst ihSecond
    exact raw_old_agree_trans ihFirst ihSecond (raw_record_named_eval_heap_growth first).1
  next =>
    intro bindingCost childCost st st1 st2 address arguments environment tag functionTail parameters savedBodyTail
      ignored bodyTail body rest extended result events before after functionFields parameterFields binding
      currentFields bodyFields child ih
    have frame:=AssemblyLisp.pairlis_old_frame (pairlis_cost_erases binding)
    exact raw_old_agree_trans frame.2 ih frame.1
  next =>
    intro childCost lookupCost st out symbol arguments environment function result events before after
      dispatch lookup child ih
    exact ih
  next =>
    intro st symbol arguments environment p tail q rest names dispatch first second;exact fun _ _=>rfl
  next =>
    intro st symbol arguments environment p tail q rest names dispatch first second
    exact raw_alloc_old_agree st p q
  next =>
    intro st symbol arguments environment p rest names dispatch first;exact fun _ _=>rfl
  next =>
    intro st symbol arguments environment p rest x y names dispatch first second;exact fun _ _=>rfl
  next =>
    intro st symbol arguments environment p rest x y names dispatch first second;exact fun _ _=>rfl
  next =>
    intro primitiveCost st out symbol arguments environment p rest result events before after dispatch fetched primitive
    exact raw_record_named_read_old_agree primitive
  next =>
    intro primitiveCost st out symbol arguments environment p rest result events before after dispatch fetched primitive
    have original:=print_builtin_cost_erases browserPrintContext before.spelling primitive.2.2
    have frame:=(AssemblyPrinter.print_builtin_frame original).1
    intro address old
    rw [frame]
))

/-- All18 raw named source rules preserve every cell before the call's entry
    frontier. Both original GC orders and raw READ/PRINT are retained. No closure,
    tree representation, child liveness or machine-run premise is assumed. -/
theorem raw_record_named_eval_old_agree {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat} {before after : SourceNames}
    (source : RawRecordNamedEvalCost metadata st expression environment out result events cost before after) :
    OldAgree st.data.heap out.data.heap st.data.next := by
  refine RawRecordNamedEvalCost.rec
    (motive_1:=fun st _ _ out _ _ _ _ _ _=>OldAgree st.data.heap out.data.heap st.data.next)
    (motive_2:=fun st _ _ out _ _ _ _ _ _=>OldAgree st.data.heap out.data.heap st.data.next)
    (motive_3:=fun st _ _ out _ _ _ _ _ _=>OldAgree st.data.heap out.data.heap st.data.next)
    (motive_4:=fun st _ _ _ out _ _ _ _ _ _=>OldAgree st.data.heap out.data.heap st.data.next)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  raw_heap_frame_branches

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.raw_old_agree_trans
#print axioms SectorLisp.WasmBridge.raw_alloc_old_agree
#print axioms SectorLisp.WasmBridge.raw_record_named_read_old_agree
#print axioms SectorLisp.WasmBridge.raw_record_named_eval_old_agree

#print axioms SectorLisp.WasmBridge.raw_read_cost_old_agree
