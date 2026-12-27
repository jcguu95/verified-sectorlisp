import SectorLispWasm.RepairedOriginalResourceCost

namespace SectorLisp.WasmBridge

/-- A finite EXACT original Eval cost and one heap/name entry budget
construct capacities at every nested node, retaining all18 source branches,
both GC orders and every PRINT alias. No child resource or machine certificate
is assumed. Original metadata annotation and encoding remain separate. -/
theorem original_eval_resource_certificate {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat} {before after : SourceNames}
    (source : NamedEvalCost metadata st expression environment out result events cost before after) :
    ∀ ceiling : EvaluationCeiling, st.data.next+cost≤ceiling.heap → after.finish≤ceiling.atoms →
      OriginalResourceEvalCost metadata ceiling st expression environment out result events cost before after := by
  refine NamedEvalCost.rec
    (motive_1:=fun st expression environment out result events cost before after _=>∀ ceiling : EvaluationCeiling, st.data.next+cost≤ceiling.heap → after.finish≤ceiling.atoms → OriginalResourceEvalCost metadata ceiling st expression environment out result events cost before after)
    (motive_2:=fun st arguments environment out result events cost before after _=>∀ ceiling : EvaluationCeiling, st.data.next+cost≤ceiling.heap → after.finish≤ceiling.atoms → OriginalResourceEvlisCost metadata ceiling st arguments environment out result events cost before after)
    (motive_3:=fun st clauses environment out result events cost before after _=>∀ ceiling : EvaluationCeiling, st.data.next+cost≤ceiling.heap → after.finish≤ceiling.atoms → OriginalResourceEvconCost metadata ceiling st clauses environment out result events cost before after)
    (motive_4:=fun st function arguments environment out result events cost before after _=>∀ ceiling : EvaluationCeiling, st.data.next+cost≤ceiling.heap → after.finish≤ceiling.atoms → OriginalResourceApplyCost metadata ceiling st function arguments environment out result events cost before after)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  · intro st environment names ceiling budget atoms
    exact .nil st environment names ⟨by omega,atoms⟩
  · intro lookupCost st symbol environment result names nonzero lookup ceiling budget atoms
    exact .symbol nonzero lookup ⟨by omega,atoms⟩
  · intro st address arguments environment value rest names first second ceiling budget atoms
    exact .quoted first second ⟨by omega,atoms⟩
  · intro childCost st out address clauses environment result events before after first child ih ceiling budget atoms
    have childBudget : st.data.next+childCost≤ceiling.heap := by omega
    exact .conditional first (ih ceiling childBudget atoms)
      (original_evcon_node_resources child childBudget atoms).2
  · intro firstCost gcCost secondCost st st1 st2 address function arguments environment values result
      firstEvents secondEvents heap next root before middle after first notQuote notCond head tail gc ihHead ihTail ceiling budget atoms
    have budgets:=original_application_source_budgets head tail gc budget
    obtain ⟨added,records,frontier⟩:=named_apply_cost_extension tail
    have middleAtoms : middle.finish≤ceiling.atoms := by omega
    exact .application first notQuote notCond (ihHead ceiling budgets.1 middleAtoms)
      (ihTail ceiling budgets.2.1 atoms) gc budgets.2.2.2.1 ⟨budgets.2.2.2.2,atoms⟩
  · intro st environment names ceiling budget atoms
    exact .nil st environment names ⟨by omega,atoms⟩
  · intro firstCost secondCost st st1 st2 arguments expression savedTail environment value values
      ev1 ev2 before middle after nonempty fetched first second ihFirst ihSecond ceiling budget atoms
    obtain ⟨firstBudget,secondBudget,middleAtoms,firstResources,secondResources,finalResources⟩:=
      original_evlis_cons_source_resources first second budget atoms
    exact .cons nonempty fetched (ihFirst ceiling firstBudget middleAtoms)
      (ihSecond ceiling secondBudget atoms) finalResources
  · intro firstCost secondCost st st1 st2 clauses clause rest test payload environment predicate
      currentClause currentRest ignored bodyTail body bodyRest result ev1 ev2 before middle after
      clausesFields clauseFields first nonzero currentFields currentClauseFields bodyFields second ihFirst ihSecond ceiling budget atoms
    obtain ⟨firstBudget,secondBudget,middleAtoms,firstResources,secondResources,finalResources⟩:=
      original_evcon_selected_source_resources first second budget atoms
    exact .selected clausesFields clauseFields (ihFirst ceiling firstBudget middleAtoms) nonzero
      currentFields currentClauseFields bodyFields (ihSecond ceiling secondBudget atoms) finalResources
  · intro firstCost secondCost st st1 st2 clauses clause rest test payload environment ignored tail
      result ev1 ev2 before middle after clausesFields clauseFields first currentFields second ihFirst ihSecond ceiling budget atoms
    obtain ⟨firstBudget,secondBudget,middleAtoms,firstResources,secondResources,finalResources⟩:=
      original_evcon_skipped_source_resources first second budget atoms
    exact .skipped clausesFields clauseFields (ihFirst ceiling firstBudget middleAtoms)
      currentFields (ihSecond ceiling secondBudget atoms) finalResources
  · intro bindingCost childCost st st1 st2 address arguments environment tag functionTail parameters savedBodyTail
      ignored bodyTail body rest extended result events before after functionFields parameterFields binding
      currentFields bodyFields child ih ceiling budget atoms
    obtain ⟨childBudget,bindingBound,initialResources,finalResources⟩:=
      original_anonymous_apply_source_resources binding child budget atoms
    exact .anonymous functionFields parameterFields binding currentFields bodyFields
      (ih ceiling childBudget atoms) bindingBound finalResources
  · intro childCost lookupCost st out symbol arguments environment function result events before after
      dispatch lookup child ih ceiling budget atoms
    have childBudget : st.data.next+childCost≤ceiling.heap := by omega
    exact .resolve dispatch lookup (ih ceiling childBudget atoms)
      (original_apply_node_resources child childBudget atoms).2
  · intro st symbol arguments environment p tail q rest names dispatch first second ceiling budget atoms
    exact .eq dispatch first second ⟨by omega,atoms⟩
  · intro st symbol arguments environment p tail q rest names dispatch first second ceiling budget atoms
    exact .cons dispatch first second ⟨by dsimp only [AssemblyLisp.alloc,Lisp.alloc];omega,atoms⟩
  · intro st symbol arguments environment p rest names dispatch first ceiling budget atoms
    exact .atom dispatch first ⟨by omega,atoms⟩
  · intro st symbol arguments environment p rest x y names dispatch first second ceiling budget atoms
    exact .car dispatch first second ⟨by omega,atoms⟩
  · intro st symbol arguments environment p rest x y names dispatch first second ceiling budget atoms
    exact .cdr dispatch first second ⟨by omega,atoms⟩
  · intro primitiveCost st out symbol arguments environment p rest result events before after dispatch fetched primitive ceiling budget atoms
    have growth:=original_named_read_heap_growth primitive
    have bound : out.data.next≤ceiling.heap := by unfold RecordHeapGrowth at growth;omega
    exact .read dispatch fetched primitive ⟨bound,atoms⟩
  · intro primitiveCost st out symbol arguments environment p rest result events before after dispatch fetched primitive ceiling budget atoms
    have original:=print_builtin_cost_erases browserPrintContext before.spelling primitive.2.2
    have frame:=(AssemblyPrinter.print_builtin_frame original).1
    exact .print dispatch fetched primitive ⟨by rw [frame];omega,atoms⟩

/-- A finite EXACT original Evlis cost and one heap/name entry budget
construct capacities at every nested node, retaining all18 source branches,
both GC orders and every PRINT alias. No child resource or machine certificate
is assumed. Original metadata annotation and encoding remain separate. -/
theorem original_evlis_resource_certificate {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {arguments environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat} {before after : SourceNames}
    (source : NamedEvlisCost metadata st arguments environment out result events cost before after) :
    ∀ ceiling : EvaluationCeiling, st.data.next+cost≤ceiling.heap → after.finish≤ceiling.atoms →
      OriginalResourceEvlisCost metadata ceiling st arguments environment out result events cost before after := by
  refine NamedEvlisCost.rec
    (motive_1:=fun _ _ _ _ _ _ _ _ _ _=>True)
    (motive_2:=fun st arguments environment out result events cost before after _=>∀ ceiling : EvaluationCeiling, st.data.next+cost≤ceiling.heap → after.finish≤ceiling.atoms → OriginalResourceEvlisCost metadata ceiling st arguments environment out result events cost before after)
    (motive_3:=fun _ _ _ _ _ _ _ _ _ _=>True)
    (motive_4:=fun _ _ _ _ _ _ _ _ _ _ _=>True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  all_goals try (intros;exact True.intro)
  · intro st environment names ceiling budget atoms
    exact .nil st environment names ⟨by omega,atoms⟩
  · intro firstCost secondCost st st1 st2 arguments expression savedTail environment value values
      ev1 ev2 before middle after nonempty fetched first second ihFirst ihSecond ceiling budget atoms
    obtain ⟨firstBudget,secondBudget,middleAtoms,firstResources,secondResources,finalResources⟩:=
      original_evlis_cons_source_resources first second budget atoms
    exact .cons nonempty fetched (original_eval_resource_certificate first ceiling firstBudget middleAtoms)
      (ihSecond ceiling secondBudget atoms) finalResources

/-- A finite EXACT original Evcon cost and one heap/name entry budget
construct capacities at every nested node, retaining all18 source branches,
both GC orders and every PRINT alias. No child resource or machine certificate
is assumed. Original metadata annotation and encoding remain separate. -/
theorem original_evcon_resource_certificate {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {clauses environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat} {before after : SourceNames}
    (source : NamedEvconCost metadata st clauses environment out result events cost before after) :
    ∀ ceiling : EvaluationCeiling, st.data.next+cost≤ceiling.heap → after.finish≤ceiling.atoms →
      OriginalResourceEvconCost metadata ceiling st clauses environment out result events cost before after := by
  refine NamedEvconCost.rec
    (motive_1:=fun _ _ _ _ _ _ _ _ _ _=>True)
    (motive_2:=fun _ _ _ _ _ _ _ _ _ _=>True)
    (motive_3:=fun st clauses environment out result events cost before after _=>∀ ceiling : EvaluationCeiling, st.data.next+cost≤ceiling.heap → after.finish≤ceiling.atoms → OriginalResourceEvconCost metadata ceiling st clauses environment out result events cost before after)
    (motive_4:=fun _ _ _ _ _ _ _ _ _ _ _=>True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  all_goals try (intros;exact True.intro)
  · intro firstCost secondCost st st1 st2 clauses clause rest test payload environment predicate
      currentClause currentRest ignored bodyTail body bodyRest result ev1 ev2 before middle after
      clausesFields clauseFields first nonzero currentFields currentClauseFields bodyFields second ihFirst ihSecond ceiling budget atoms
    obtain ⟨firstBudget,secondBudget,middleAtoms,firstResources,secondResources,finalResources⟩:=
      original_evcon_selected_source_resources first second budget atoms
    exact .selected clausesFields clauseFields (original_eval_resource_certificate first ceiling firstBudget middleAtoms) nonzero
      currentFields currentClauseFields bodyFields (original_eval_resource_certificate second ceiling secondBudget atoms) finalResources
  · intro firstCost secondCost st st1 st2 clauses clause rest test payload environment ignored tail
      result ev1 ev2 before middle after clausesFields clauseFields first currentFields second ihFirst ihSecond ceiling budget atoms
    obtain ⟨firstBudget,secondBudget,middleAtoms,firstResources,secondResources,finalResources⟩:=
      original_evcon_skipped_source_resources first second budget atoms
    exact .skipped clausesFields clauseFields (original_eval_resource_certificate first ceiling firstBudget middleAtoms)
      currentFields (ihSecond ceiling secondBudget atoms) finalResources

/-- A finite EXACT original Apply cost and one heap/name entry budget
construct capacities at every nested node, retaining all18 source branches,
both GC orders and every PRINT alias. No child resource or machine certificate
is assumed. Original metadata annotation and encoding remain separate. -/
theorem original_apply_resource_certificate {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {function arguments environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat} {before after : SourceNames}
    (source : NamedApplyCost metadata st function arguments environment out result events cost before after) :
    ∀ ceiling : EvaluationCeiling, st.data.next+cost≤ceiling.heap → after.finish≤ceiling.atoms →
      OriginalResourceApplyCost metadata ceiling st function arguments environment out result events cost before after := by
  refine NamedApplyCost.rec
    (motive_1:=fun _ _ _ _ _ _ _ _ _ _=>True)
    (motive_2:=fun _ _ _ _ _ _ _ _ _ _=>True)
    (motive_3:=fun _ _ _ _ _ _ _ _ _ _=>True)
    (motive_4:=fun st function arguments environment out result events cost before after _=>∀ ceiling : EvaluationCeiling, st.data.next+cost≤ceiling.heap → after.finish≤ceiling.atoms → OriginalResourceApplyCost metadata ceiling st function arguments environment out result events cost before after)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  all_goals try (intros;exact True.intro)
  · intro bindingCost childCost st st1 st2 address arguments environment tag functionTail parameters savedBodyTail
      ignored bodyTail body rest extended result events before after functionFields parameterFields binding
      currentFields bodyFields child ih ceiling budget atoms
    obtain ⟨childBudget,bindingBound,initialResources,finalResources⟩:=
      original_anonymous_apply_source_resources binding child budget atoms
    exact .anonymous functionFields parameterFields binding currentFields bodyFields
      (original_eval_resource_certificate child ceiling childBudget atoms) bindingBound finalResources
  · intro childCost lookupCost st out symbol arguments environment function result events before after
      dispatch lookup child ih ceiling budget atoms
    have childBudget : st.data.next+childCost≤ceiling.heap := by omega
    exact .resolve dispatch lookup (ih ceiling childBudget atoms)
      (original_apply_node_resources child childBudget atoms).2
  · intro st symbol arguments environment p tail q rest names dispatch first second ceiling budget atoms
    exact .eq dispatch first second ⟨by omega,atoms⟩
  · intro st symbol arguments environment p tail q rest names dispatch first second ceiling budget atoms
    exact .cons dispatch first second ⟨by dsimp only [AssemblyLisp.alloc,Lisp.alloc];omega,atoms⟩
  · intro st symbol arguments environment p rest names dispatch first ceiling budget atoms
    exact .atom dispatch first ⟨by omega,atoms⟩
  · intro st symbol arguments environment p rest x y names dispatch first second ceiling budget atoms
    exact .car dispatch first second ⟨by omega,atoms⟩
  · intro st symbol arguments environment p rest x y names dispatch first second ceiling budget atoms
    exact .cdr dispatch first second ⟨by omega,atoms⟩
  · intro primitiveCost st out symbol arguments environment p rest result events before after dispatch fetched primitive ceiling budget atoms
    have growth:=original_named_read_heap_growth primitive
    have bound : out.data.next≤ceiling.heap := by unfold RecordHeapGrowth at growth;omega
    exact .read dispatch fetched primitive ⟨bound,atoms⟩
  · intro primitiveCost st out symbol arguments environment p rest result events before after dispatch fetched primitive ceiling budget atoms
    have original:=print_builtin_cost_erases browserPrintContext before.spelling primitive.2.2
    have frame:=(AssemblyPrinter.print_builtin_frame original).1
    exact .print dispatch fetched primitive ⟨by rw [frame];omega,atoms⟩

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.original_eval_resource_certificate
#print axioms SectorLisp.WasmBridge.original_evlis_resource_certificate
#print axioms SectorLisp.WasmBridge.original_evcon_resource_certificate
#print axioms SectorLisp.WasmBridge.original_apply_resource_certificate
