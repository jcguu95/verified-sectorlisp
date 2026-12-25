import SectorLispWasm.RepairedNamedEvaluationEvconCases
import SectorLispWasm.RepairedNamedUniformPrimitives
import SectorLispWasm.RepairedNamedEvaluationBase
import SectorLispWasm.RepairedNamedEvaluationConditional
import SectorLispWasm.RepairedNamedEvaluationOrdinary
import SectorLispWasm.RepairedNamedEvaluationEvlis
import SectorLispWasm.RepairedNamedEvaluationEvcon
import SectorLispWasm.RepairedNamedEvaluationResolve
import SectorLispWasm.RepairedNamedEvaluationAnonymous
import SectorLispWasm.RepairedNamedEvaluationApplicationCollected
import SectorLispWasm.RepairedEvaluatorRuntime
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.CertifiedSourceProperties

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/- COMPLETE mutual ACTUAL construction for the explicitly certified SOURCE relation.
All18 branches, recursive children and original callers are constructed, with the
same full fixed-name state/I-O contract and no callee/run/post-state oracle.
SOURCE certificate existence, original annotation completeness, arbitrary mixed-GC
identity compatibility remain separate OPEN duties. Concrete current profiles and
initialized state are supplied by RepairedEvaluatorProfiles and RepairedInitializedEvaluator. -/
/-- All recursive IHs are discharged by the FOUR source recursors. The conclusion
is conditional on explicit SOURCE certificates and concrete instance bindings;
this theorem does not establish original-scope annotation or certificate completeness. -/
theorem certified_eval_simulation (env : CurrentEvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (metadata : PrimitiveSourceMetadata) (ceiling : EvaluationCeiling)
    (profile : EvaluatorCopyProfile env.toEvaluatorRuntime) (maximum : profile.runtime.maxPages=bounds.maxPages)
    (collectorAddress : Nat) (collectorBinding : profile.runtime.inst.funcs[16]?=some collectorAddress)
    (collectorClosure : profile.runtime.funcs[collectorAddress]?=some
      (.funcNative profile.runtime.inst (.tf [.i32,.i32] [.i32]) [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body))
    (printer : ListRuntime) (printerBindings : EvaluatorPrintBindings env.toEvaluatorRuntime printer)
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : CertifiedEvalCost metadata ceiling st expression environment out result events cost before after) :
    NamedEvaluationSimulation env.toEvaluatorRuntime bounds b st out before after result events cost ceiling (evaluationCall 22 expression environment) := by
  refine CertifiedEvalCost.rec
    (motive_1:=fun st expression environment out result events cost before after _=>NamedEvaluationSimulation env.toEvaluatorRuntime bounds b st out before after result events cost ceiling (evaluationCall 22 expression environment))
    (motive_2:=fun st expression environment out result events cost before after _=>NamedEvaluationSimulation env.toEvaluatorRuntime bounds b st out before after result events cost ceiling (evaluationCall 17 expression environment))
    (motive_3:=fun st expression environment out result events cost before after _=>NamedEvaluationSimulation env.toEvaluatorRuntime bounds b st out before after result events cost ceiling (evaluationCall 18 expression environment))
    (motive_4:=fun st function arguments environment out result events cost before after _=>NamedEvaluationSimulation env.toEvaluatorRuntime bounds b st out before after result events cost ceiling (applyCall function arguments environment))
    ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_ source
  · intro st environment names resources
    exact named_evaluation_eval_nil env.toEvaluatorRuntime bounds b names st environment ceiling
  · intro lookupCost st symbol environment result names different lookup encoded resources
    exact named_evaluation_symbol_simulation env.toEvaluatorRuntime bounds b names st symbol environment result lookupCost
      ceiling different lookup encoded
  · intro st address arguments environment value rest names found valueFound resources
    exact named_evaluation_quote_simulation env.toEvaluatorRuntime bounds b names (originalPrimitiveEffects metadata)
      st address environment arguments value rest ceiling found valueFound
  · intro childCost st out address clauses environment result events before after found child resources ih
    exact named_evaluation_conditional env.toEvaluatorRuntime bounds b before after st out address clauses environment result
      events childCost ceiling found ih
  · intro firstCost gcCost secondCost st st1 st2 address function arguments environment values result firstEvents secondEvents
      heap next root before middle after found notQuote notCond firstSource secondSource gcSource compatibility resources firstIH secondIH
    obtain ⟨v,represented,capacity⟩:=compatibility.copy
    simpa only [Nat.add_assoc] using named_evaluation_ordinary_collected env.toEvaluatorRuntime bounds b
      profile maximum collectorAddress collectorBinding collectorClosure metadata before middle after st st1 st2
      function arguments environment values result root heap next firstEvents secondEvents firstCost secondCost gcCost ceiling
      (certified_evlis_cost_erases firstSource) (certified_apply_cost_erases secondSource)
      compatibility.collected gcSource compatibility.ordered compatibility.markBound v represented capacity
      resources.heap firstIH secondIH address found notQuote notCond
  · intro st environment names resources
    exact named_evaluation_evlis_nil env.toEvaluatorRuntime bounds b names st environment ceiling
  · intro firstCost secondCost st st1 st2 arguments expression savedTail environment value values ev1 ev2 before middle after
      different found headSource tailSource resources headIH tailIH
    exact named_evaluation_evlis_cons env.toEvaluatorRuntime bounds b metadata before middle after st st1 st2
      arguments expression savedTail environment value values ev1 ev2 firstCost secondCost ceiling different found
      (certified_eval_cost_erases headSource) (certified_evlis_cost_erases tailSource) resources.heap headIH tailIH
  · intro firstCost secondCost st st1 st2 clauses clause rest test payload environment predicate currentClause currentRest ignored
      bodyTail body bodyRest result ev1 ev2 before middle after node found predicateSource different current clauseFound bodyFound
      bodySource resources predicateIH bodyIH
    exact named_evaluation_evcon_selected env bounds b metadata before middle after st st1 st2 clauses environment clause rest
      test payload predicate currentClause currentRest ignored bodyTail body bodyRest result ev1 ev2 firstCost secondCost ceiling
      node found (certified_eval_cost_erases predicateSource) different current clauseFound bodyFound predicateIH bodyIH
  · intro firstCost secondCost st st1 st2 clauses clause rest test payload environment ignored tail result ev1 ev2 before middle after
      node found predicateSource current tailSource resources predicateIH tailIH
    exact named_evaluation_evcon_skipped env bounds b metadata before middle after st st1 st2 clauses environment clause rest
      test payload ignored tail result ev1 ev2 firstCost secondCost ceiling node found
      (certified_eval_cost_erases predicateSource) current predicateIH tailIH
  · intro bindingCost childCost st st1 st2 address arguments environment tag functionTail parameters savedBodyTail ignored bodyTail body
      rest extended result events before after found tailFound binding current bodyFound childSource bindingBound encoded resources ih
    exact named_evaluation_anonymous_simulation env.toEvaluatorRuntime bounds b before after st st2 st1 address
      arguments environment tag functionTail parameters savedBodyTail extended ignored bodyTail body rest result events
      bindingCost childCost ceiling found tailFound binding current bodyFound bindingBound encoded ih
  · intro childCost lookupCost st out symbol arguments environment function result events before after kind lookup childSource encoded resources ih
    exact named_evaluation_resolve_simulation env.toEvaluatorRuntime bounds b before after st out symbol arguments environment
      function result events lookupCost childCost ceiling lookup kind encoded ih
  · intro st symbol arguments environment p tail q rest names kind found secondFound resources
    exact named_uniform_apply_eq env.toEvaluatorRuntime bounds b names st symbol arguments environment p tail q rest ceiling kind found secondFound
  · intro st symbol arguments environment p tail q rest names kind found secondFound resources
    exact named_uniform_apply_cons env.toEvaluatorRuntime bounds b names st symbol arguments environment p tail q rest ceiling kind found secondFound resources.heap
  · intro st symbol arguments environment p rest names kind found resources
    exact named_uniform_apply_atom env.toEvaluatorRuntime bounds b names st symbol arguments environment p rest ceiling kind found
  · intro st symbol arguments environment p rest x y names kind found field resources
    exact named_uniform_apply_car env.toEvaluatorRuntime bounds b names st symbol arguments environment p rest x y ceiling kind found field
  · intro st symbol arguments environment p rest x y names kind found field resources
    exact named_uniform_apply_cdr env.toEvaluatorRuntime bounds b names st symbol arguments environment p rest x y ceiling kind found field
  · intro primitiveCost st out symbol arguments environment p rest result events before after kind found read resources
    intro fuel steps pending hits s m caller w dynamic inputs named
    simpa only [Nat.add_comm] using named_source_read_simulation env.toEvaluatorRuntime bounds b read kind found ceiling
      fuel steps pending hits s m caller w dynamic (by simpa only [Nat.add_comm] using inputs) named resources.heap resources.atoms
  · intro primitiveCost st out symbol arguments environment p rest result events before after kind found print window resources
    intro fuel steps pending hits s m caller w dynamic inputs named
    simpa only [Nat.add_comm] using named_source_print_simulation env.toEvaluatorRuntime bounds b printer printerBindings print kind found ceiling
      fuel steps pending hits s m caller w dynamic (by simpa only [Nat.add_comm] using inputs) named window

/-- All recursive IHs are discharged by the FOUR source recursors. The conclusion
is conditional on explicit SOURCE certificates and concrete instance bindings;
this theorem does not establish original-scope annotation or certificate completeness. -/
theorem certified_evlis_simulation (env : CurrentEvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (metadata : PrimitiveSourceMetadata) (ceiling : EvaluationCeiling)
    (profile : EvaluatorCopyProfile env.toEvaluatorRuntime) (maximum : profile.runtime.maxPages=bounds.maxPages)
    (collectorAddress : Nat) (collectorBinding : profile.runtime.inst.funcs[16]?=some collectorAddress)
    (collectorClosure : profile.runtime.funcs[collectorAddress]?=some
      (.funcNative profile.runtime.inst (.tf [.i32,.i32] [.i32]) [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body))
    (printer : ListRuntime) (printerBindings : EvaluatorPrintBindings env.toEvaluatorRuntime printer)
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : CertifiedEvlisCost metadata ceiling st expression environment out result events cost before after) :
    NamedEvaluationSimulation env.toEvaluatorRuntime bounds b st out before after result events cost ceiling (evaluationCall 17 expression environment) := by
  refine CertifiedEvlisCost.rec
    (motive_1:=fun st expression environment out result events cost before after _=>NamedEvaluationSimulation env.toEvaluatorRuntime bounds b st out before after result events cost ceiling (evaluationCall 22 expression environment))
    (motive_2:=fun st expression environment out result events cost before after _=>NamedEvaluationSimulation env.toEvaluatorRuntime bounds b st out before after result events cost ceiling (evaluationCall 17 expression environment))
    (motive_3:=fun st expression environment out result events cost before after _=>NamedEvaluationSimulation env.toEvaluatorRuntime bounds b st out before after result events cost ceiling (evaluationCall 18 expression environment))
    (motive_4:=fun st function arguments environment out result events cost before after _=>NamedEvaluationSimulation env.toEvaluatorRuntime bounds b st out before after result events cost ceiling (applyCall function arguments environment))
    ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_ source
  · intro st environment names resources
    exact named_evaluation_eval_nil env.toEvaluatorRuntime bounds b names st environment ceiling
  · intro lookupCost st symbol environment result names different lookup encoded resources
    exact named_evaluation_symbol_simulation env.toEvaluatorRuntime bounds b names st symbol environment result lookupCost
      ceiling different lookup encoded
  · intro st address arguments environment value rest names found valueFound resources
    exact named_evaluation_quote_simulation env.toEvaluatorRuntime bounds b names (originalPrimitiveEffects metadata)
      st address environment arguments value rest ceiling found valueFound
  · intro childCost st out address clauses environment result events before after found child resources ih
    exact named_evaluation_conditional env.toEvaluatorRuntime bounds b before after st out address clauses environment result
      events childCost ceiling found ih
  · intro firstCost gcCost secondCost st st1 st2 address function arguments environment values result firstEvents secondEvents
      heap next root before middle after found notQuote notCond firstSource secondSource gcSource compatibility resources firstIH secondIH
    obtain ⟨v,represented,capacity⟩:=compatibility.copy
    simpa only [Nat.add_assoc] using named_evaluation_ordinary_collected env.toEvaluatorRuntime bounds b
      profile maximum collectorAddress collectorBinding collectorClosure metadata before middle after st st1 st2
      function arguments environment values result root heap next firstEvents secondEvents firstCost secondCost gcCost ceiling
      (certified_evlis_cost_erases firstSource) (certified_apply_cost_erases secondSource)
      compatibility.collected gcSource compatibility.ordered compatibility.markBound v represented capacity
      resources.heap firstIH secondIH address found notQuote notCond
  · intro st environment names resources
    exact named_evaluation_evlis_nil env.toEvaluatorRuntime bounds b names st environment ceiling
  · intro firstCost secondCost st st1 st2 arguments expression savedTail environment value values ev1 ev2 before middle after
      different found headSource tailSource resources headIH tailIH
    exact named_evaluation_evlis_cons env.toEvaluatorRuntime bounds b metadata before middle after st st1 st2
      arguments expression savedTail environment value values ev1 ev2 firstCost secondCost ceiling different found
      (certified_eval_cost_erases headSource) (certified_evlis_cost_erases tailSource) resources.heap headIH tailIH
  · intro firstCost secondCost st st1 st2 clauses clause rest test payload environment predicate currentClause currentRest ignored
      bodyTail body bodyRest result ev1 ev2 before middle after node found predicateSource different current clauseFound bodyFound
      bodySource resources predicateIH bodyIH
    exact named_evaluation_evcon_selected env bounds b metadata before middle after st st1 st2 clauses environment clause rest
      test payload predicate currentClause currentRest ignored bodyTail body bodyRest result ev1 ev2 firstCost secondCost ceiling
      node found (certified_eval_cost_erases predicateSource) different current clauseFound bodyFound predicateIH bodyIH
  · intro firstCost secondCost st st1 st2 clauses clause rest test payload environment ignored tail result ev1 ev2 before middle after
      node found predicateSource current tailSource resources predicateIH tailIH
    exact named_evaluation_evcon_skipped env bounds b metadata before middle after st st1 st2 clauses environment clause rest
      test payload ignored tail result ev1 ev2 firstCost secondCost ceiling node found
      (certified_eval_cost_erases predicateSource) current predicateIH tailIH
  · intro bindingCost childCost st st1 st2 address arguments environment tag functionTail parameters savedBodyTail ignored bodyTail body
      rest extended result events before after found tailFound binding current bodyFound childSource bindingBound encoded resources ih
    exact named_evaluation_anonymous_simulation env.toEvaluatorRuntime bounds b before after st st2 st1 address
      arguments environment tag functionTail parameters savedBodyTail extended ignored bodyTail body rest result events
      bindingCost childCost ceiling found tailFound binding current bodyFound bindingBound encoded ih
  · intro childCost lookupCost st out symbol arguments environment function result events before after kind lookup childSource encoded resources ih
    exact named_evaluation_resolve_simulation env.toEvaluatorRuntime bounds b before after st out symbol arguments environment
      function result events lookupCost childCost ceiling lookup kind encoded ih
  · intro st symbol arguments environment p tail q rest names kind found secondFound resources
    exact named_uniform_apply_eq env.toEvaluatorRuntime bounds b names st symbol arguments environment p tail q rest ceiling kind found secondFound
  · intro st symbol arguments environment p tail q rest names kind found secondFound resources
    exact named_uniform_apply_cons env.toEvaluatorRuntime bounds b names st symbol arguments environment p tail q rest ceiling kind found secondFound resources.heap
  · intro st symbol arguments environment p rest names kind found resources
    exact named_uniform_apply_atom env.toEvaluatorRuntime bounds b names st symbol arguments environment p rest ceiling kind found
  · intro st symbol arguments environment p rest x y names kind found field resources
    exact named_uniform_apply_car env.toEvaluatorRuntime bounds b names st symbol arguments environment p rest x y ceiling kind found field
  · intro st symbol arguments environment p rest x y names kind found field resources
    exact named_uniform_apply_cdr env.toEvaluatorRuntime bounds b names st symbol arguments environment p rest x y ceiling kind found field
  · intro primitiveCost st out symbol arguments environment p rest result events before after kind found read resources
    intro fuel steps pending hits s m caller w dynamic inputs named
    simpa only [Nat.add_comm] using named_source_read_simulation env.toEvaluatorRuntime bounds b read kind found ceiling
      fuel steps pending hits s m caller w dynamic (by simpa only [Nat.add_comm] using inputs) named resources.heap resources.atoms
  · intro primitiveCost st out symbol arguments environment p rest result events before after kind found print window resources
    intro fuel steps pending hits s m caller w dynamic inputs named
    simpa only [Nat.add_comm] using named_source_print_simulation env.toEvaluatorRuntime bounds b printer printerBindings print kind found ceiling
      fuel steps pending hits s m caller w dynamic (by simpa only [Nat.add_comm] using inputs) named window

/-- All recursive IHs are discharged by the FOUR source recursors. The conclusion
is conditional on explicit SOURCE certificates and concrete instance bindings;
this theorem does not establish original-scope annotation or certificate completeness. -/
theorem certified_evcon_simulation (env : CurrentEvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (metadata : PrimitiveSourceMetadata) (ceiling : EvaluationCeiling)
    (profile : EvaluatorCopyProfile env.toEvaluatorRuntime) (maximum : profile.runtime.maxPages=bounds.maxPages)
    (collectorAddress : Nat) (collectorBinding : profile.runtime.inst.funcs[16]?=some collectorAddress)
    (collectorClosure : profile.runtime.funcs[collectorAddress]?=some
      (.funcNative profile.runtime.inst (.tf [.i32,.i32] [.i32]) [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body))
    (printer : ListRuntime) (printerBindings : EvaluatorPrintBindings env.toEvaluatorRuntime printer)
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : CertifiedEvconCost metadata ceiling st expression environment out result events cost before after) :
    NamedEvaluationSimulation env.toEvaluatorRuntime bounds b st out before after result events cost ceiling (evaluationCall 18 expression environment) := by
  refine CertifiedEvconCost.rec
    (motive_1:=fun st expression environment out result events cost before after _=>NamedEvaluationSimulation env.toEvaluatorRuntime bounds b st out before after result events cost ceiling (evaluationCall 22 expression environment))
    (motive_2:=fun st expression environment out result events cost before after _=>NamedEvaluationSimulation env.toEvaluatorRuntime bounds b st out before after result events cost ceiling (evaluationCall 17 expression environment))
    (motive_3:=fun st expression environment out result events cost before after _=>NamedEvaluationSimulation env.toEvaluatorRuntime bounds b st out before after result events cost ceiling (evaluationCall 18 expression environment))
    (motive_4:=fun st function arguments environment out result events cost before after _=>NamedEvaluationSimulation env.toEvaluatorRuntime bounds b st out before after result events cost ceiling (applyCall function arguments environment))
    ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_ source
  · intro st environment names resources
    exact named_evaluation_eval_nil env.toEvaluatorRuntime bounds b names st environment ceiling
  · intro lookupCost st symbol environment result names different lookup encoded resources
    exact named_evaluation_symbol_simulation env.toEvaluatorRuntime bounds b names st symbol environment result lookupCost
      ceiling different lookup encoded
  · intro st address arguments environment value rest names found valueFound resources
    exact named_evaluation_quote_simulation env.toEvaluatorRuntime bounds b names (originalPrimitiveEffects metadata)
      st address environment arguments value rest ceiling found valueFound
  · intro childCost st out address clauses environment result events before after found child resources ih
    exact named_evaluation_conditional env.toEvaluatorRuntime bounds b before after st out address clauses environment result
      events childCost ceiling found ih
  · intro firstCost gcCost secondCost st st1 st2 address function arguments environment values result firstEvents secondEvents
      heap next root before middle after found notQuote notCond firstSource secondSource gcSource compatibility resources firstIH secondIH
    obtain ⟨v,represented,capacity⟩:=compatibility.copy
    simpa only [Nat.add_assoc] using named_evaluation_ordinary_collected env.toEvaluatorRuntime bounds b
      profile maximum collectorAddress collectorBinding collectorClosure metadata before middle after st st1 st2
      function arguments environment values result root heap next firstEvents secondEvents firstCost secondCost gcCost ceiling
      (certified_evlis_cost_erases firstSource) (certified_apply_cost_erases secondSource)
      compatibility.collected gcSource compatibility.ordered compatibility.markBound v represented capacity
      resources.heap firstIH secondIH address found notQuote notCond
  · intro st environment names resources
    exact named_evaluation_evlis_nil env.toEvaluatorRuntime bounds b names st environment ceiling
  · intro firstCost secondCost st st1 st2 arguments expression savedTail environment value values ev1 ev2 before middle after
      different found headSource tailSource resources headIH tailIH
    exact named_evaluation_evlis_cons env.toEvaluatorRuntime bounds b metadata before middle after st st1 st2
      arguments expression savedTail environment value values ev1 ev2 firstCost secondCost ceiling different found
      (certified_eval_cost_erases headSource) (certified_evlis_cost_erases tailSource) resources.heap headIH tailIH
  · intro firstCost secondCost st st1 st2 clauses clause rest test payload environment predicate currentClause currentRest ignored
      bodyTail body bodyRest result ev1 ev2 before middle after node found predicateSource different current clauseFound bodyFound
      bodySource resources predicateIH bodyIH
    exact named_evaluation_evcon_selected env bounds b metadata before middle after st st1 st2 clauses environment clause rest
      test payload predicate currentClause currentRest ignored bodyTail body bodyRest result ev1 ev2 firstCost secondCost ceiling
      node found (certified_eval_cost_erases predicateSource) different current clauseFound bodyFound predicateIH bodyIH
  · intro firstCost secondCost st st1 st2 clauses clause rest test payload environment ignored tail result ev1 ev2 before middle after
      node found predicateSource current tailSource resources predicateIH tailIH
    exact named_evaluation_evcon_skipped env bounds b metadata before middle after st st1 st2 clauses environment clause rest
      test payload ignored tail result ev1 ev2 firstCost secondCost ceiling node found
      (certified_eval_cost_erases predicateSource) current predicateIH tailIH
  · intro bindingCost childCost st st1 st2 address arguments environment tag functionTail parameters savedBodyTail ignored bodyTail body
      rest extended result events before after found tailFound binding current bodyFound childSource bindingBound encoded resources ih
    exact named_evaluation_anonymous_simulation env.toEvaluatorRuntime bounds b before after st st2 st1 address
      arguments environment tag functionTail parameters savedBodyTail extended ignored bodyTail body rest result events
      bindingCost childCost ceiling found tailFound binding current bodyFound bindingBound encoded ih
  · intro childCost lookupCost st out symbol arguments environment function result events before after kind lookup childSource encoded resources ih
    exact named_evaluation_resolve_simulation env.toEvaluatorRuntime bounds b before after st out symbol arguments environment
      function result events lookupCost childCost ceiling lookup kind encoded ih
  · intro st symbol arguments environment p tail q rest names kind found secondFound resources
    exact named_uniform_apply_eq env.toEvaluatorRuntime bounds b names st symbol arguments environment p tail q rest ceiling kind found secondFound
  · intro st symbol arguments environment p tail q rest names kind found secondFound resources
    exact named_uniform_apply_cons env.toEvaluatorRuntime bounds b names st symbol arguments environment p tail q rest ceiling kind found secondFound resources.heap
  · intro st symbol arguments environment p rest names kind found resources
    exact named_uniform_apply_atom env.toEvaluatorRuntime bounds b names st symbol arguments environment p rest ceiling kind found
  · intro st symbol arguments environment p rest x y names kind found field resources
    exact named_uniform_apply_car env.toEvaluatorRuntime bounds b names st symbol arguments environment p rest x y ceiling kind found field
  · intro st symbol arguments environment p rest x y names kind found field resources
    exact named_uniform_apply_cdr env.toEvaluatorRuntime bounds b names st symbol arguments environment p rest x y ceiling kind found field
  · intro primitiveCost st out symbol arguments environment p rest result events before after kind found read resources
    intro fuel steps pending hits s m caller w dynamic inputs named
    simpa only [Nat.add_comm] using named_source_read_simulation env.toEvaluatorRuntime bounds b read kind found ceiling
      fuel steps pending hits s m caller w dynamic (by simpa only [Nat.add_comm] using inputs) named resources.heap resources.atoms
  · intro primitiveCost st out symbol arguments environment p rest result events before after kind found print window resources
    intro fuel steps pending hits s m caller w dynamic inputs named
    simpa only [Nat.add_comm] using named_source_print_simulation env.toEvaluatorRuntime bounds b printer printerBindings print kind found ceiling
      fuel steps pending hits s m caller w dynamic (by simpa only [Nat.add_comm] using inputs) named window

/-- All recursive IHs are discharged by the FOUR source recursors. The conclusion
is conditional on explicit SOURCE certificates and concrete instance bindings;
this theorem does not establish original-scope annotation or certificate completeness. -/
theorem certified_apply_simulation (env : CurrentEvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (metadata : PrimitiveSourceMetadata) (ceiling : EvaluationCeiling)
    (profile : EvaluatorCopyProfile env.toEvaluatorRuntime) (maximum : profile.runtime.maxPages=bounds.maxPages)
    (collectorAddress : Nat) (collectorBinding : profile.runtime.inst.funcs[16]?=some collectorAddress)
    (collectorClosure : profile.runtime.funcs[collectorAddress]?=some
      (.funcNative profile.runtime.inst (.tf [.i32,.i32] [.i32]) [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body))
    (printer : ListRuntime) (printerBindings : EvaluatorPrintBindings env.toEvaluatorRuntime printer)
    {st out : AssemblyLisp.EvalState} {function arguments environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : CertifiedApplyCost metadata ceiling st function arguments environment out result events cost before after) :
    NamedEvaluationSimulation env.toEvaluatorRuntime bounds b st out before after result events cost ceiling (applyCall function arguments environment) := by
  refine CertifiedApplyCost.rec
    (motive_1:=fun st expression environment out result events cost before after _=>NamedEvaluationSimulation env.toEvaluatorRuntime bounds b st out before after result events cost ceiling (evaluationCall 22 expression environment))
    (motive_2:=fun st expression environment out result events cost before after _=>NamedEvaluationSimulation env.toEvaluatorRuntime bounds b st out before after result events cost ceiling (evaluationCall 17 expression environment))
    (motive_3:=fun st expression environment out result events cost before after _=>NamedEvaluationSimulation env.toEvaluatorRuntime bounds b st out before after result events cost ceiling (evaluationCall 18 expression environment))
    (motive_4:=fun st function arguments environment out result events cost before after _=>NamedEvaluationSimulation env.toEvaluatorRuntime bounds b st out before after result events cost ceiling (applyCall function arguments environment))
    ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_ source
  · intro st environment names resources
    exact named_evaluation_eval_nil env.toEvaluatorRuntime bounds b names st environment ceiling
  · intro lookupCost st symbol environment result names different lookup encoded resources
    exact named_evaluation_symbol_simulation env.toEvaluatorRuntime bounds b names st symbol environment result lookupCost
      ceiling different lookup encoded
  · intro st address arguments environment value rest names found valueFound resources
    exact named_evaluation_quote_simulation env.toEvaluatorRuntime bounds b names (originalPrimitiveEffects metadata)
      st address environment arguments value rest ceiling found valueFound
  · intro childCost st out address clauses environment result events before after found child resources ih
    exact named_evaluation_conditional env.toEvaluatorRuntime bounds b before after st out address clauses environment result
      events childCost ceiling found ih
  · intro firstCost gcCost secondCost st st1 st2 address function arguments environment values result firstEvents secondEvents
      heap next root before middle after found notQuote notCond firstSource secondSource gcSource compatibility resources firstIH secondIH
    obtain ⟨v,represented,capacity⟩:=compatibility.copy
    simpa only [Nat.add_assoc] using named_evaluation_ordinary_collected env.toEvaluatorRuntime bounds b
      profile maximum collectorAddress collectorBinding collectorClosure metadata before middle after st st1 st2
      function arguments environment values result root heap next firstEvents secondEvents firstCost secondCost gcCost ceiling
      (certified_evlis_cost_erases firstSource) (certified_apply_cost_erases secondSource)
      compatibility.collected gcSource compatibility.ordered compatibility.markBound v represented capacity
      resources.heap firstIH secondIH address found notQuote notCond
  · intro st environment names resources
    exact named_evaluation_evlis_nil env.toEvaluatorRuntime bounds b names st environment ceiling
  · intro firstCost secondCost st st1 st2 arguments expression savedTail environment value values ev1 ev2 before middle after
      different found headSource tailSource resources headIH tailIH
    exact named_evaluation_evlis_cons env.toEvaluatorRuntime bounds b metadata before middle after st st1 st2
      arguments expression savedTail environment value values ev1 ev2 firstCost secondCost ceiling different found
      (certified_eval_cost_erases headSource) (certified_evlis_cost_erases tailSource) resources.heap headIH tailIH
  · intro firstCost secondCost st st1 st2 clauses clause rest test payload environment predicate currentClause currentRest ignored
      bodyTail body bodyRest result ev1 ev2 before middle after node found predicateSource different current clauseFound bodyFound
      bodySource resources predicateIH bodyIH
    exact named_evaluation_evcon_selected env bounds b metadata before middle after st st1 st2 clauses environment clause rest
      test payload predicate currentClause currentRest ignored bodyTail body bodyRest result ev1 ev2 firstCost secondCost ceiling
      node found (certified_eval_cost_erases predicateSource) different current clauseFound bodyFound predicateIH bodyIH
  · intro firstCost secondCost st st1 st2 clauses clause rest test payload environment ignored tail result ev1 ev2 before middle after
      node found predicateSource current tailSource resources predicateIH tailIH
    exact named_evaluation_evcon_skipped env bounds b metadata before middle after st st1 st2 clauses environment clause rest
      test payload ignored tail result ev1 ev2 firstCost secondCost ceiling node found
      (certified_eval_cost_erases predicateSource) current predicateIH tailIH
  · intro bindingCost childCost st st1 st2 address arguments environment tag functionTail parameters savedBodyTail ignored bodyTail body
      rest extended result events before after found tailFound binding current bodyFound childSource bindingBound encoded resources ih
    exact named_evaluation_anonymous_simulation env.toEvaluatorRuntime bounds b before after st st2 st1 address
      arguments environment tag functionTail parameters savedBodyTail extended ignored bodyTail body rest result events
      bindingCost childCost ceiling found tailFound binding current bodyFound bindingBound encoded ih
  · intro childCost lookupCost st out symbol arguments environment function result events before after kind lookup childSource encoded resources ih
    exact named_evaluation_resolve_simulation env.toEvaluatorRuntime bounds b before after st out symbol arguments environment
      function result events lookupCost childCost ceiling lookup kind encoded ih
  · intro st symbol arguments environment p tail q rest names kind found secondFound resources
    exact named_uniform_apply_eq env.toEvaluatorRuntime bounds b names st symbol arguments environment p tail q rest ceiling kind found secondFound
  · intro st symbol arguments environment p tail q rest names kind found secondFound resources
    exact named_uniform_apply_cons env.toEvaluatorRuntime bounds b names st symbol arguments environment p tail q rest ceiling kind found secondFound resources.heap
  · intro st symbol arguments environment p rest names kind found resources
    exact named_uniform_apply_atom env.toEvaluatorRuntime bounds b names st symbol arguments environment p rest ceiling kind found
  · intro st symbol arguments environment p rest x y names kind found field resources
    exact named_uniform_apply_car env.toEvaluatorRuntime bounds b names st symbol arguments environment p rest x y ceiling kind found field
  · intro st symbol arguments environment p rest x y names kind found field resources
    exact named_uniform_apply_cdr env.toEvaluatorRuntime bounds b names st symbol arguments environment p rest x y ceiling kind found field
  · intro primitiveCost st out symbol arguments environment p rest result events before after kind found read resources
    intro fuel steps pending hits s m caller w dynamic inputs named
    simpa only [Nat.add_comm] using named_source_read_simulation env.toEvaluatorRuntime bounds b read kind found ceiling
      fuel steps pending hits s m caller w dynamic (by simpa only [Nat.add_comm] using inputs) named resources.heap resources.atoms
  · intro primitiveCost st out symbol arguments environment p rest result events before after kind found print window resources
    intro fuel steps pending hits s m caller w dynamic inputs named
    simpa only [Nat.add_comm] using named_source_print_simulation env.toEvaluatorRuntime bounds b printer printerBindings print kind found ceiling
      fuel steps pending hits s m caller w dynamic (by simpa only [Nat.add_comm] using inputs) named window

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.certified_eval_simulation
#print axioms SectorLisp.WasmBridge.RepairedReader.certified_evlis_simulation
#print axioms SectorLisp.WasmBridge.RepairedReader.certified_evcon_simulation
#print axioms SectorLisp.WasmBridge.RepairedReader.certified_apply_simulation
