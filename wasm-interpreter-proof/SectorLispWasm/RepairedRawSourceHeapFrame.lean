import SectorLispWasm.RepairedRawNamedSourceCost
import SectorLispWasm.RepairedRawGcClosure

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader

private theorem read_keeps {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {arguments first environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat} {before after : SourceNames}
    (source : RawRecordNamedReadCost metadata st arguments first environment out result events cost before after) :
    Lisp.Keeps st.data out.data := by
  obtain ⟨reader,final,boundary,initial,finish,old,new,parsed,read,eq⟩ := source
  subst st
  subst out
  subst final
  have frame := AssemblyReader.read_heap_frame (read_cost_erases browserReaderContext read)
  exact ⟨frame.1,frame.2.1⟩

private theorem print_keeps {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {arguments first environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat} {before after : SourceNames}
    (source : RawRecordNamedPrintCost metadata st arguments first environment out result events cost before after) :
    Lisp.Keeps st.data out.data := by
  obtain ⟨registers,requests,args,word,live,rfl,events⟩ := source.2.2
  exact Lisp.keeps_refl st.data

macro "raw_heap_frame_branches" : tactic => `(tactic| (
  next => intro st environment names;exact Lisp.keeps_refl st.data
  next => intro lookupCost st symbol environment result names nonzero lookup;exact Lisp.keeps_refl st.data
  next => intro st address arguments environment value rest names first second;exact Lisp.keeps_refl st.data
  next => intro childCost st out address clauses environment result events before after first child ih;exact ih
  next =>
    intro firstCost gcCost secondCost st st1 st2 address function arguments environment values result
      firstEvents secondEvents heap next root before middle after first notQuote notCond head tail gc ihHead ihTail
    have kept := Lisp.keeps_trans ihHead ihTail
    have agree := heap_collect_old_agree (heap_collect_cost_erases gc) kept.1
    exact ⟨(heap_collect_cost_ticks gc).1,fun address old=>(agree address old).trans (kept.2 address old)⟩
  next => intro st environment names;exact Lisp.keeps_refl st.data
  next =>
    intro firstCost secondCost st st1 st2 arguments expression savedTail environment value values
      ev1 ev2 before middle after nonempty fetched first second ihFirst ihSecond
    exact Lisp.keeps_trans (Lisp.keeps_trans ihFirst ihSecond) (Lisp.alloc_keeps st2.data value values)
  next =>
    intro firstCost secondCost st st1 st2 clauses clause rest test payload environment predicate
      currentClause currentRest ignored bodyTail body bodyRest result ev1 ev2 before middle after
      clausesFields clauseFields first nonzero currentFields currentClauseFields bodyFields second ihFirst ihSecond
    exact Lisp.keeps_trans ihFirst ihSecond
  next =>
    intro firstCost secondCost st st1 st2 clauses clause rest test payload environment ignored tail
      result ev1 ev2 before middle after clausesFields clauseFields first currentFields second ihFirst ihSecond
    exact Lisp.keeps_trans ihFirst ihSecond
  next =>
    intro bindingCost childCost st st1 st2 address arguments environment tag functionTail parameters savedBodyTail
      ignored bodyTail body rest extended result events before after functionFields parameterFields binding
      currentFields bodyFields child ih
    exact Lisp.keeps_trans (AssemblyLisp.pairlis_old_frame (pairlis_cost_erases binding)) ih
  next => intro childCost lookupCost st out symbol arguments environment function result events before after dispatch lookup child ih;exact ih
  next => intro st symbol arguments environment p tail q rest names dispatch first second;exact Lisp.keeps_refl st.data
  next => intro st symbol arguments environment p tail q rest names dispatch first second;exact Lisp.alloc_keeps st.data p q
  next => intro st symbol arguments environment p rest names dispatch first;exact Lisp.keeps_refl st.data
  next => intro st symbol arguments environment p rest x y names dispatch first second;exact Lisp.keeps_refl st.data
  next => intro st symbol arguments environment p rest x y names dispatch first second;exact Lisp.keeps_refl st.data
  next => intro primitiveCost st out symbol arguments environment p rest result events before after dispatch fetched primitive;exact read_keeps primitive
  next => intro primitiveCost st out symbol arguments environment p rest result events before after dispatch fetched primitive;exact print_keeps primitive
))

/-- Every original raw named source branch preserves its entry heap prefix and
    frontier. Both mixed GC orders and all original PRINT aliases are retained;
    no heap validity, child liveness, metadata stability or machine run is assumed. -/
theorem raw_eval_keeps {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat} {before after : SourceNames}
    (source : RawRecordNamedEvalCost metadata st expression environment out result events cost before after) :
    Lisp.Keeps st.data out.data := by
  refine RawRecordNamedEvalCost.rec
    (motive_1:=fun st _ _ out _ _ _ _ _ _=>Lisp.Keeps st.data out.data)
    (motive_2:=fun st _ _ out _ _ _ _ _ _=>Lisp.Keeps st.data out.data)
    (motive_3:=fun st _ _ out _ _ _ _ _ _=>Lisp.Keeps st.data out.data)
    (motive_4:=fun st _ _ _ out _ _ _ _ _ _=>Lisp.Keeps st.data out.data)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  raw_heap_frame_branches

/-- Every original raw named source branch preserves its entry heap prefix and
    frontier. Both mixed GC orders and all original PRINT aliases are retained;
    no heap validity, child liveness, metadata stability or machine run is assumed. -/
theorem raw_evlis_keeps {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {arguments environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat} {before after : SourceNames}
    (source : RawRecordNamedEvlisCost metadata st arguments environment out result events cost before after) :
    Lisp.Keeps st.data out.data := by
  refine RawRecordNamedEvlisCost.rec
    (motive_1:=fun st _ _ out _ _ _ _ _ _=>Lisp.Keeps st.data out.data)
    (motive_2:=fun st _ _ out _ _ _ _ _ _=>Lisp.Keeps st.data out.data)
    (motive_3:=fun st _ _ out _ _ _ _ _ _=>Lisp.Keeps st.data out.data)
    (motive_4:=fun st _ _ _ out _ _ _ _ _ _=>Lisp.Keeps st.data out.data)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  raw_heap_frame_branches

/-- Every original raw named source branch preserves its entry heap prefix and
    frontier. Both mixed GC orders and all original PRINT aliases are retained;
    no heap validity, child liveness, metadata stability or machine run is assumed. -/
theorem raw_evcon_keeps {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {clauses environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat} {before after : SourceNames}
    (source : RawRecordNamedEvconCost metadata st clauses environment out result events cost before after) :
    Lisp.Keeps st.data out.data := by
  refine RawRecordNamedEvconCost.rec
    (motive_1:=fun st _ _ out _ _ _ _ _ _=>Lisp.Keeps st.data out.data)
    (motive_2:=fun st _ _ out _ _ _ _ _ _=>Lisp.Keeps st.data out.data)
    (motive_3:=fun st _ _ out _ _ _ _ _ _=>Lisp.Keeps st.data out.data)
    (motive_4:=fun st _ _ _ out _ _ _ _ _ _=>Lisp.Keeps st.data out.data)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  raw_heap_frame_branches

/-- Every original raw named source branch preserves its entry heap prefix and
    frontier. Both mixed GC orders and all original PRINT aliases are retained;
    no heap validity, child liveness, metadata stability or machine run is assumed. -/
theorem raw_apply_keeps {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {function arguments environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat} {before after : SourceNames}
    (source : RawRecordNamedApplyCost metadata st function arguments environment out result events cost before after) :
    Lisp.Keeps st.data out.data := by
  refine RawRecordNamedApplyCost.rec
    (motive_1:=fun st _ _ out _ _ _ _ _ _=>Lisp.Keeps st.data out.data)
    (motive_2:=fun st _ _ out _ _ _ _ _ _=>Lisp.Keeps st.data out.data)
    (motive_3:=fun st _ _ out _ _ _ _ _ _=>Lisp.Keeps st.data out.data)
    (motive_4:=fun st _ _ _ out _ _ _ _ _ _=>Lisp.Keeps st.data out.data)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  raw_heap_frame_branches

private theorem keeps_closed_prefix {st out : Lisp.State} {mark : Nat}
    (kept : Lisp.Keeps st out) (lower : mark≤st.next) (closed : OldClosed st.heap mark) :
    OldClosed out.heap mark := by
  intro address p q old found
  have original : st.heap address=some (p,q) :=
    (kept.2 address (by omega)).symm.trans found
  exact closed address p q old original

/-- The actual all18 Evlis/Apply children derive the GC input prefix closure
    from the parent entry closure, and original mixed-order GC derives output
    closure. Old cells keep their exact contents. No child frame, global heap
    ordering/liveness, atomic-field duty or desired output closure is supplied. -/
theorem raw_application_gc_closed {metadata : PrimitiveSourceMetadata}
    {st st1 st2 : AssemblyLisp.EvalState} {arguments function environment values result root : Ptr}
    {firstEvents secondEvents : List X86.BiosEvent} {firstCost secondCost gcCost next : Nat}
    {before middle after : SourceNames} {heap : Heap}
    (head : RawRecordNamedEvlisCost metadata st arguments environment st1 values firstEvents firstCost before middle)
    (tail : RawRecordNamedApplyCost metadata st1 function values environment st2 result secondEvents secondCost middle after)
    (gc : HeapCollectCost st.data.next st2.data.heap st2.data.next result heap next root gcCost)
    (closed : OldClosed st.data.heap st.data.next) :
    OldClosed st2.data.heap st.data.next ∧ OldClosed heap next ∧
      OldAgree st.data.heap heap st.data.next := by
  have kept := Lisp.keeps_trans (raw_evlis_keeps head) (raw_apply_keeps tail)
  have closedBefore := keeps_closed_prefix kept (Nat.le_refl _) closed
  have source := heap_collect_cost_erases gc
  exact ⟨closedBefore,heap_collect_closed source kept.1 closedBefore,
    fun address old=>(heap_collect_old_agree source kept.1 address old).trans (kept.2 address old)⟩

/-- Original READ followed by arbitrary all18 named Evlis/Apply children and
    either original GC order establishes both collection closures directly.
    READ supplies parent closure; source recursors supply both child frames.
    The evaluator may refresh atomic fields/reset its host input, since only
    its exact parsed heap state is matched. Input heap validity remains explicit;
    no metadata stability, source certificate or future machine state is assumed. -/
theorem raw_read_application_gc_closed {context : AssemblyReader.ReaderContext}
    {initial parsed : AssemblyReader.ReaderState} {readResult : Ptr} {readEvents : List X86.BiosEvent}
    (read : AssemblyReader.Read context initial parsed readResult readEvents)
    (valid : Lisp.Valid initial.eval.data)
    {metadata : PrimitiveSourceMetadata} {st st1 st2 : AssemblyLisp.EvalState}
    (dataEq : st.data=parsed.eval.data) {arguments function environment values result root : Ptr}
    {firstEvents secondEvents : List X86.BiosEvent} {firstCost secondCost gcCost next : Nat}
    {before middle after : SourceNames} {heap : Heap}
    (head : RawRecordNamedEvlisCost metadata st arguments environment st1 values firstEvents firstCost before middle)
    (tail : RawRecordNamedApplyCost metadata st1 function values environment st2 result secondEvents secondCost middle after)
    (gc : HeapCollectCost st.data.next st2.data.heap st2.data.next result heap next root gcCost) :
    OldClosed st2.data.heap st.data.next ∧ OldClosed heap next ∧
      OldAgree st.data.heap heap st.data.next := by
  apply raw_application_gc_closed head tail gc
  rw [dataEq]
  exact read_heap_closed read valid parsed.eval.data.next

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.raw_eval_keeps
#print axioms SectorLisp.WasmBridge.RawGcBoundary.raw_evlis_keeps
#print axioms SectorLisp.WasmBridge.RawGcBoundary.raw_evcon_keeps
#print axioms SectorLisp.WasmBridge.RawGcBoundary.raw_apply_keeps
#print axioms SectorLisp.WasmBridge.RawGcBoundary.raw_application_gc_closed
#print axioms SectorLisp.WasmBridge.RawGcBoundary.raw_read_application_gc_closed
