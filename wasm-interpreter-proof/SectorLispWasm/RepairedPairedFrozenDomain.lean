import SectorLispWasm.RepairedPairedFrozenRead
import SectorLispWasm.NamedSourceProperties

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm

/-- Original named READ preserves its frozen atomic map by the finite parser,
independently of metadata coherence and without choosing a new source view. -/
theorem named_read_frozen_atomic {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {arguments first environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat} {before after : SourceNames}
    (source : NamedReadCost metadata st arguments first environment out result events cost before after) :
    out.atomicFields=st.atomicFields := by
  obtain ⟨reader,final,boundary,initial,finish,old,new,read⟩:=source
  rw [←finish,←initial]
  exact SourceHeap.read_atomic_fields browserReaderContext (st:=readRawState reader)
    (read_cost_erases browserReaderContext read)

/-- Original PRINT preserves the frozen atomic map for every allowed returned
alias and its exact source registers/events, with no canonical result premise. -/
theorem named_print_frozen_atomic {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {arguments first environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat} {before after : SourceNames}
    (source : NamedPrintCost metadata st arguments first environment out result events cost before after) :
    out.atomicFields=st.atomicFields := by
  exact (AssemblyPrinter.print_builtin_frame
    (print_builtin_cost_erases browserPrintContext before.spelling source.2.2)).2.1

/-- All eighteen original named source constructors preserve the protected
frozen field domain. Both mixed GC choices and every original PRINT alias are
retained. The finite READ/PRINT frames and source name-frontier extension derive
the result without heap validity, metadata stability, a refreshed source map or
any machine/callee premise. Initialization supplies the entry domain. -/
theorem named_eval_frozen_domain {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : NamedEvalCost metadata st expression environment out result events cost before after)
    (below : ∀ symbol p q,st.atomicFields symbol=some (p,q) → symbol+3<before.finish) :
    ∀ symbol p q,out.atomicFields symbol=some (p,q) → symbol+3<after.finish := by
  have atomic : out.atomicFields=st.atomicFields := by
    refine NamedEvalCost.rec
      (motive_1:=fun st _ _ out _ _ _ _ _ _=>out.atomicFields=st.atomicFields)
      (motive_2:=fun st _ _ out _ _ _ _ _ _=>out.atomicFields=st.atomicFields)
      (motive_3:=fun st _ _ out _ _ _ _ _ _=>out.atomicFields=st.atomicFields)
      (motive_4:=fun st _ _ _ out _ _ _ _ _ _=>out.atomicFields=st.atomicFields)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
    · intro st environment names;rfl
    · intro lookupCost st symbol environment result names nonzero lookup;rfl
    · intro st address arguments environment value rest names first second;rfl
    · intro childCost st out address clauses environment result events before after first child ih;exact ih
    · intro firstCost gcCost secondCost st st1 st2 address function arguments environment values result firstEvents secondEvents
        heap next root before middle after first notQuote notCond head tail gc ihHead ihTail
      change st2.atomicFields=st.atomicFields
      exact ihTail.trans ihHead
    · intro st environment names;rfl
    · intro firstCost secondCost st st1 st2 arguments expression savedTail environment value values ev1 ev2 before middle after
        nonempty fetched head tail ihHead ihTail
      change st2.atomicFields=st.atomicFields
      exact ihTail.trans ihHead
    · intro firstCost secondCost st st1 st2 clauses clause rest test payload environment predicate currentClause currentRest
        ignored bodyTail body bodyRest result ev1 ev2 before middle after node found head different current clauseFound bodyFound tail ihHead ihTail
      exact ihTail.trans ihHead
    · intro firstCost secondCost st st1 st2 clauses clause rest test payload environment ignored tail result ev1 ev2 before middle after
        node found head current second ihHead ihTail
      exact ihTail.trans ihHead
    · intro bindingCost childCost st st1 st2 address arguments environment tag functionTail parameters savedBodyTail ignored bodyTail body
        rest extended result events before after first second binding current bodyFound child ih
      exact ih
    · intro childCost lookupCost st out symbol arguments environment resolved result events before after kind lookup child ih
      exact ih
    · intro st symbol arguments environment p tail q rest names kind first second;rfl
    · intro st symbol arguments environment p tail q rest names kind first second;rfl
    · intro st symbol arguments environment p rest names kind first;rfl
    · intro st symbol arguments environment p rest x y names kind first second;rfl
    · intro st symbol arguments environment p rest x y names kind first second;rfl
    · intro primitiveCost st out symbol arguments environment p rest result events before after kind found primitive
      exact named_read_frozen_atomic primitive
    · intro primitiveCost st out symbol arguments environment p rest result events before after kind found primitive
      exact named_print_frozen_atomic primitive
  obtain ⟨added,records,frontier⟩:=named_eval_cost_extension source
  intro symbol p q found
  rw [atomic] at found
  exact Nat.lt_of_lt_of_le (below symbol p q found) frontier

/-- All eighteen original named source constructors preserve the protected
frozen field domain. Both mixed GC choices and every original PRINT alias are
retained. The finite READ/PRINT frames and source name-frontier extension derive
the result without heap validity, metadata stability, a refreshed source map or
any machine/callee premise. Initialization supplies the entry domain. -/
theorem named_evlis_frozen_domain {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : NamedEvlisCost metadata st expression environment out result events cost before after)
    (below : ∀ symbol p q,st.atomicFields symbol=some (p,q) → symbol+3<before.finish) :
    ∀ symbol p q,out.atomicFields symbol=some (p,q) → symbol+3<after.finish := by
  have atomic : out.atomicFields=st.atomicFields := by
    refine NamedEvlisCost.rec
      (motive_1:=fun st _ _ out _ _ _ _ _ _=>out.atomicFields=st.atomicFields)
      (motive_2:=fun st _ _ out _ _ _ _ _ _=>out.atomicFields=st.atomicFields)
      (motive_3:=fun st _ _ out _ _ _ _ _ _=>out.atomicFields=st.atomicFields)
      (motive_4:=fun st _ _ _ out _ _ _ _ _ _=>out.atomicFields=st.atomicFields)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
    · intro st environment names;rfl
    · intro lookupCost st symbol environment result names nonzero lookup;rfl
    · intro st address arguments environment value rest names first second;rfl
    · intro childCost st out address clauses environment result events before after first child ih;exact ih
    · intro firstCost gcCost secondCost st st1 st2 address function arguments environment values result firstEvents secondEvents
        heap next root before middle after first notQuote notCond head tail gc ihHead ihTail
      change st2.atomicFields=st.atomicFields
      exact ihTail.trans ihHead
    · intro st environment names;rfl
    · intro firstCost secondCost st st1 st2 arguments expression savedTail environment value values ev1 ev2 before middle after
        nonempty fetched head tail ihHead ihTail
      change st2.atomicFields=st.atomicFields
      exact ihTail.trans ihHead
    · intro firstCost secondCost st st1 st2 clauses clause rest test payload environment predicate currentClause currentRest
        ignored bodyTail body bodyRest result ev1 ev2 before middle after node found head different current clauseFound bodyFound tail ihHead ihTail
      exact ihTail.trans ihHead
    · intro firstCost secondCost st st1 st2 clauses clause rest test payload environment ignored tail result ev1 ev2 before middle after
        node found head current second ihHead ihTail
      exact ihTail.trans ihHead
    · intro bindingCost childCost st st1 st2 address arguments environment tag functionTail parameters savedBodyTail ignored bodyTail body
        rest extended result events before after first second binding current bodyFound child ih
      exact ih
    · intro childCost lookupCost st out symbol arguments environment resolved result events before after kind lookup child ih
      exact ih
    · intro st symbol arguments environment p tail q rest names kind first second;rfl
    · intro st symbol arguments environment p tail q rest names kind first second;rfl
    · intro st symbol arguments environment p rest names kind first;rfl
    · intro st symbol arguments environment p rest x y names kind first second;rfl
    · intro st symbol arguments environment p rest x y names kind first second;rfl
    · intro primitiveCost st out symbol arguments environment p rest result events before after kind found primitive
      exact named_read_frozen_atomic primitive
    · intro primitiveCost st out symbol arguments environment p rest result events before after kind found primitive
      exact named_print_frozen_atomic primitive
  obtain ⟨added,records,frontier⟩:=named_evlis_cost_extension source
  intro symbol p q found
  rw [atomic] at found
  exact Nat.lt_of_lt_of_le (below symbol p q found) frontier

/-- All eighteen original named source constructors preserve the protected
frozen field domain. Both mixed GC choices and every original PRINT alias are
retained. The finite READ/PRINT frames and source name-frontier extension derive
the result without heap validity, metadata stability, a refreshed source map or
any machine/callee premise. Initialization supplies the entry domain. -/
theorem named_evcon_frozen_domain {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : NamedEvconCost metadata st expression environment out result events cost before after)
    (below : ∀ symbol p q,st.atomicFields symbol=some (p,q) → symbol+3<before.finish) :
    ∀ symbol p q,out.atomicFields symbol=some (p,q) → symbol+3<after.finish := by
  have atomic : out.atomicFields=st.atomicFields := by
    refine NamedEvconCost.rec
      (motive_1:=fun st _ _ out _ _ _ _ _ _=>out.atomicFields=st.atomicFields)
      (motive_2:=fun st _ _ out _ _ _ _ _ _=>out.atomicFields=st.atomicFields)
      (motive_3:=fun st _ _ out _ _ _ _ _ _=>out.atomicFields=st.atomicFields)
      (motive_4:=fun st _ _ _ out _ _ _ _ _ _=>out.atomicFields=st.atomicFields)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
    · intro st environment names;rfl
    · intro lookupCost st symbol environment result names nonzero lookup;rfl
    · intro st address arguments environment value rest names first second;rfl
    · intro childCost st out address clauses environment result events before after first child ih;exact ih
    · intro firstCost gcCost secondCost st st1 st2 address function arguments environment values result firstEvents secondEvents
        heap next root before middle after first notQuote notCond head tail gc ihHead ihTail
      change st2.atomicFields=st.atomicFields
      exact ihTail.trans ihHead
    · intro st environment names;rfl
    · intro firstCost secondCost st st1 st2 arguments expression savedTail environment value values ev1 ev2 before middle after
        nonempty fetched head tail ihHead ihTail
      change st2.atomicFields=st.atomicFields
      exact ihTail.trans ihHead
    · intro firstCost secondCost st st1 st2 clauses clause rest test payload environment predicate currentClause currentRest
        ignored bodyTail body bodyRest result ev1 ev2 before middle after node found head different current clauseFound bodyFound tail ihHead ihTail
      exact ihTail.trans ihHead
    · intro firstCost secondCost st st1 st2 clauses clause rest test payload environment ignored tail result ev1 ev2 before middle after
        node found head current second ihHead ihTail
      exact ihTail.trans ihHead
    · intro bindingCost childCost st st1 st2 address arguments environment tag functionTail parameters savedBodyTail ignored bodyTail body
        rest extended result events before after first second binding current bodyFound child ih
      exact ih
    · intro childCost lookupCost st out symbol arguments environment resolved result events before after kind lookup child ih
      exact ih
    · intro st symbol arguments environment p tail q rest names kind first second;rfl
    · intro st symbol arguments environment p tail q rest names kind first second;rfl
    · intro st symbol arguments environment p rest names kind first;rfl
    · intro st symbol arguments environment p rest x y names kind first second;rfl
    · intro st symbol arguments environment p rest x y names kind first second;rfl
    · intro primitiveCost st out symbol arguments environment p rest result events before after kind found primitive
      exact named_read_frozen_atomic primitive
    · intro primitiveCost st out symbol arguments environment p rest result events before after kind found primitive
      exact named_print_frozen_atomic primitive
  obtain ⟨added,records,frontier⟩:=named_evcon_cost_extension source
  intro symbol p q found
  rw [atomic] at found
  exact Nat.lt_of_lt_of_le (below symbol p q found) frontier

/-- All eighteen original named source constructors preserve the protected
frozen field domain. Both mixed GC choices and every original PRINT alias are
retained. The finite READ/PRINT frames and source name-frontier extension derive
the result without heap validity, metadata stability, a refreshed source map or
any machine/callee premise. Initialization supplies the entry domain. -/
theorem named_apply_frozen_domain {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {function arguments environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : NamedApplyCost metadata st function arguments environment out result events cost before after)
    (below : ∀ symbol p q,st.atomicFields symbol=some (p,q) → symbol+3<before.finish) :
    ∀ symbol p q,out.atomicFields symbol=some (p,q) → symbol+3<after.finish := by
  have atomic : out.atomicFields=st.atomicFields := by
    refine NamedApplyCost.rec
      (motive_1:=fun st _ _ out _ _ _ _ _ _=>out.atomicFields=st.atomicFields)
      (motive_2:=fun st _ _ out _ _ _ _ _ _=>out.atomicFields=st.atomicFields)
      (motive_3:=fun st _ _ out _ _ _ _ _ _=>out.atomicFields=st.atomicFields)
      (motive_4:=fun st _ _ _ out _ _ _ _ _ _=>out.atomicFields=st.atomicFields)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
    · intro st environment names;rfl
    · intro lookupCost st symbol environment result names nonzero lookup;rfl
    · intro st address arguments environment value rest names first second;rfl
    · intro childCost st out address clauses environment result events before after first child ih;exact ih
    · intro firstCost gcCost secondCost st st1 st2 address function arguments environment values result firstEvents secondEvents
        heap next root before middle after first notQuote notCond head tail gc ihHead ihTail
      change st2.atomicFields=st.atomicFields
      exact ihTail.trans ihHead
    · intro st environment names;rfl
    · intro firstCost secondCost st st1 st2 arguments expression savedTail environment value values ev1 ev2 before middle after
        nonempty fetched head tail ihHead ihTail
      change st2.atomicFields=st.atomicFields
      exact ihTail.trans ihHead
    · intro firstCost secondCost st st1 st2 clauses clause rest test payload environment predicate currentClause currentRest
        ignored bodyTail body bodyRest result ev1 ev2 before middle after node found head different current clauseFound bodyFound tail ihHead ihTail
      exact ihTail.trans ihHead
    · intro firstCost secondCost st st1 st2 clauses clause rest test payload environment ignored tail result ev1 ev2 before middle after
        node found head current second ihHead ihTail
      exact ihTail.trans ihHead
    · intro bindingCost childCost st st1 st2 address arguments environment tag functionTail parameters savedBodyTail ignored bodyTail body
        rest extended result events before after first second binding current bodyFound child ih
      exact ih
    · intro childCost lookupCost st out symbol arguments environment resolved result events before after kind lookup child ih
      exact ih
    · intro st symbol arguments environment p tail q rest names kind first second;rfl
    · intro st symbol arguments environment p tail q rest names kind first second;rfl
    · intro st symbol arguments environment p rest names kind first;rfl
    · intro st symbol arguments environment p rest x y names kind first second;rfl
    · intro st symbol arguments environment p rest x y names kind first second;rfl
    · intro primitiveCost st out symbol arguments environment p rest result events before after kind found primitive
      exact named_read_frozen_atomic primitive
    · intro primitiveCost st out symbol arguments environment p rest result events before after kind found primitive
      exact named_print_frozen_atomic primitive
  obtain ⟨added,records,frontier⟩:=named_apply_cost_extension source
  intro symbol p q found
  rw [atomic] at found
  exact Nat.lt_of_lt_of_le (below symbol p q found) frontier

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.named_read_frozen_atomic
#print axioms SectorLisp.WasmBridge.RawGcBoundary.named_print_frozen_atomic
#print axioms SectorLisp.WasmBridge.RawGcBoundary.named_eval_frozen_domain
#print axioms SectorLisp.WasmBridge.RawGcBoundary.named_evlis_frozen_domain
#print axioms SectorLisp.WasmBridge.RawGcBoundary.named_evcon_frozen_domain
#print axioms SectorLisp.WasmBridge.RawGcBoundary.named_apply_frozen_domain
