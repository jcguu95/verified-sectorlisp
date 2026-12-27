import SectorLispWasm.RepairedRawEvaluationUnorderedCollection
import SectorLispWasm.RepairedRawUniformPrimitives
import SectorLispWasm.RepairedRawEvaluationEvconCases
import SectorLispWasm.RepairedRawNamedPrimitiveSource
import SectorLispWasm.RepairedRawPrintResult
import SectorLispWasm.RepairedRawUniformBase
import SectorLispWasm.RepairedRawEvaluationConditional
import SectorLispWasm.RepairedRawEvaluationOrdinary
import SectorLispWasm.RepairedRawEvaluationEvlis
import SectorLispWasm.RepairedRawEvaluationEvcon
import SectorLispWasm.RepairedRawEvaluationResolve
import SectorLispWasm.RepairedRawEvaluationAnonymous
import SectorLispWasm.RepairedRawEvaluationApplicationCollected
import SectorLispWasm.RepairedEvaluatorRuntime
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedRawCertifiedSourceProperties

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/- Mutual ACTUAL construction for all18 explicitly certified raw-field SOURCE constructors.
All18 branches, recursive children and original callers are constructed, with the
same full raw-record-derived state/I-O contract and no callee/run/post-state oracle.
SOURCE certificate existence, original annotation completeness, arbitrary mixed-GC
identity compatibility remain separate OPEN duties. Concrete current profiles and
actual initialized records are supplied by RepairedRawInitialized. Full source/certificate/raw-field completeness remains open. -/
/-- All recursive IHs are discharged by the FOUR source recursors. The conclusion
is conditional on explicit SOURCE certificates and concrete instance bindings;
this theorem does not establish original-scope annotation or certificate completeness. -/
theorem raw_record_certified_eval_simulation (env : CurrentEvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (metadata : PrimitiveSourceMetadata) (ceiling : EvaluationCeiling)
    (profile : EvaluatorCopyProfile env.toEvaluatorRuntime) (maximum : profile.runtime.maxPages=bounds.maxPages)
    (collectorAddress : Nat) (collectorBinding : profile.runtime.inst.funcs[16]?=some collectorAddress)
    (collectorClosure : profile.runtime.funcs[collectorAddress]?=some
      (.funcNative profile.runtime.inst (.tf [.i32,.i32] [.i32]) [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body))
    (printer : ListRuntime) (printerBindings : EvaluatorPrintBindings env.toEvaluatorRuntime printer)
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : RawRecordCertifiedEvalCost metadata ceiling st expression environment out result events cost before after) :
    RawRecordEvaluationSimulation env.toEvaluatorRuntime bounds b st out before after result events cost ceiling (evaluationCall 22 expression environment) := by
  refine RawRecordCertifiedEvalCost.rec
    (motive_1:=fun st expression environment out result events cost before after _=>RawRecordEvaluationSimulation env.toEvaluatorRuntime bounds b st out before after result events cost ceiling (evaluationCall 22 expression environment))
    (motive_2:=fun st expression environment out result events cost before after _=>RawRecordEvaluationSimulation env.toEvaluatorRuntime bounds b st out before after result events cost ceiling (evaluationCall 17 expression environment))
    (motive_3:=fun st expression environment out result events cost before after _=>RawRecordEvaluationSimulation env.toEvaluatorRuntime bounds b st out before after result events cost ceiling (evaluationCall 18 expression environment))
    (motive_4:=fun st function arguments environment out result events cost before after _=>RawRecordEvaluationSimulation env.toEvaluatorRuntime bounds b st out before after result events cost ceiling (applyCall function arguments environment))
    ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_ source
  · intro st environment names resources
    exact raw_uniform_eval_nil env.toEvaluatorRuntime bounds b names st environment ceiling
  · intro lookupCost st symbol environment result names different lookup encoded resources
    exact raw_uniform_symbol env.toEvaluatorRuntime bounds b names st symbol environment result lookupCost
      ceiling different lookup encoded
  · intro st address arguments environment value rest names found valueFound resources
    exact raw_uniform_quote env.toEvaluatorRuntime bounds b names (rawPrimitiveEffects metadata)
      st address environment arguments value rest ceiling found valueFound
  · intro childCost st out address clauses environment result events before after found child resources ih
    exact raw_evaluation_conditional env.toEvaluatorRuntime bounds b before after st out address clauses environment result
      events childCost ceiling found ih
  · intro firstCost gcCost secondCost st st1 st2 address function arguments environment values result firstEvents secondEvents
      heap next root before middle after found notQuote notCond firstSource secondSource gcSource compatibility resources firstIH secondIH
    obtain ⟨v,represented,capacity⟩:=compatibility.copy
    simpa only [Nat.add_assoc] using raw_evaluation_ordinary_pointer_bounds env.toEvaluatorRuntime bounds b
      profile maximum collectorAddress collectorBinding collectorClosure before middle after st st1 st2
      function arguments environment values result root heap next firstEvents secondEvents firstCost secondCost gcCost ceiling
      (raw_record_named_evlis_source_trace (raw_record_certified_evlis_cost_erases firstSource))
      (raw_record_named_apply_source_trace (raw_record_certified_apply_cost_erases secondSource))
      compatibility.collected gcSource compatibility.children compatibility.markBound v represented capacity
      resources.heap firstIH secondIH address found notQuote notCond
  · intro st environment names resources
    exact raw_uniform_evlis_nil env.toEvaluatorRuntime bounds b names st environment ceiling
  · intro firstCost secondCost st st1 st2 arguments expression savedTail environment value values ev1 ev2 before middle after
      different found headSource tailSource resources headIH tailIH
    exact raw_evaluation_evlis_cons env.toEvaluatorRuntime bounds b (rawPrimitiveEffects metadata) before middle after st st1 st2
      arguments expression savedTail environment value values ev1 ev2 firstCost secondCost ceiling different found
      (raw_record_named_eval_original (raw_record_certified_eval_cost_erases headSource))
      (raw_record_named_evlis_original (raw_record_certified_evlis_cost_erases tailSource))
      (raw_record_named_eval_source_trace (raw_record_certified_eval_cost_erases headSource)) resources.heap headIH tailIH
  · intro firstCost secondCost st st1 st2 clauses clause rest test payload environment predicate currentClause currentRest ignored
      bodyTail body bodyRest result ev1 ev2 before middle after node found predicateSource different current clauseFound bodyFound
      bodySource resources predicateIH bodyIH
    exact raw_evaluation_evcon_selected env bounds b before middle after st st1 st2 clauses environment clause rest
      test payload predicate currentClause currentRest ignored bodyTail body bodyRest result ev1 ev2 firstCost secondCost ceiling
      node found (raw_record_named_eval_source_trace (raw_record_certified_eval_cost_erases predicateSource)) different current clauseFound bodyFound predicateIH bodyIH
  · intro firstCost secondCost st st1 st2 clauses clause rest test payload environment ignored tail result ev1 ev2 before middle after
      node found predicateSource current tailSource resources predicateIH tailIH
    exact raw_evaluation_evcon_skipped env bounds b before middle after st st1 st2 clauses environment clause rest
      test payload ignored tail result ev1 ev2 firstCost secondCost ceiling node found
      (raw_record_named_eval_source_trace (raw_record_certified_eval_cost_erases predicateSource)) current predicateIH tailIH
  · intro bindingCost childCost st st1 st2 address arguments environment tag functionTail parameters savedBodyTail ignored bodyTail body
      rest extended result events before after found tailFound binding current bodyFound childSource bindingBound encoded resources ih
    exact raw_evaluation_anonymous_simulation env.toEvaluatorRuntime bounds b before after st st2 st1 address
      arguments environment tag functionTail parameters savedBodyTail extended ignored bodyTail body rest result events
      bindingCost childCost ceiling found tailFound binding current bodyFound bindingBound encoded ih
  · intro childCost lookupCost st out symbol arguments environment function result events before after kind lookup childSource encoded resources ih
    exact raw_evaluation_resolve_simulation env.toEvaluatorRuntime bounds b before after st out symbol arguments environment
      function result events lookupCost childCost ceiling lookup kind encoded ih
  · intro st symbol arguments environment p tail q rest names kind found secondFound resources
    exact raw_uniform_apply_eq env.toEvaluatorRuntime bounds b names st symbol arguments environment p tail q rest ceiling kind found secondFound
  · intro st symbol arguments environment p tail q rest names kind found secondFound resources
    exact raw_uniform_apply_cons env.toEvaluatorRuntime bounds b names st symbol arguments environment p tail q rest ceiling kind found secondFound resources.heap
  · intro st symbol arguments environment p rest names kind found resources
    exact raw_uniform_apply_atom env.toEvaluatorRuntime bounds b names st symbol arguments environment p rest ceiling kind found
  · intro st symbol arguments environment p rest x y names kind found field resources
    exact raw_uniform_apply_car env.toEvaluatorRuntime bounds b names st symbol arguments environment p rest x y ceiling kind found field
  · intro st symbol arguments environment p rest x y names kind found field resources
    exact raw_uniform_apply_cdr env.toEvaluatorRuntime bounds b names st symbol arguments environment p rest x y ceiling kind found field
  · intro primitiveCost st out symbol arguments environment p rest result events before after kind found read resources
    intro fuel steps pending hits s m caller w dynamic inputs
    simpa only [Nat.add_comm] using raw_record_named_source_read_simulation env.toEvaluatorRuntime bounds b read kind found ceiling
      fuel steps pending hits s m caller w dynamic (by simpa only [Nat.add_comm] using inputs) resources.heap resources.atoms
  · intro primitiveCost st out symbol arguments environment p rest result events before after kind found print window resources
    intro fuel steps pending hits s m caller w dynamic inputs
    simpa only [Nat.add_comm] using raw_record_named_source_print_result_bounded env.toEvaluatorRuntime bounds b printer printerBindings print kind found ceiling
      fuel steps pending hits s m caller w dynamic (by simpa only [Nat.add_comm] using inputs) window

/-- All recursive IHs are discharged by the FOUR source recursors. The conclusion
is conditional on explicit SOURCE certificates and concrete instance bindings;
this theorem does not establish original-scope annotation or certificate completeness. -/
theorem raw_record_certified_evlis_simulation (env : CurrentEvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (metadata : PrimitiveSourceMetadata) (ceiling : EvaluationCeiling)
    (profile : EvaluatorCopyProfile env.toEvaluatorRuntime) (maximum : profile.runtime.maxPages=bounds.maxPages)
    (collectorAddress : Nat) (collectorBinding : profile.runtime.inst.funcs[16]?=some collectorAddress)
    (collectorClosure : profile.runtime.funcs[collectorAddress]?=some
      (.funcNative profile.runtime.inst (.tf [.i32,.i32] [.i32]) [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body))
    (printer : ListRuntime) (printerBindings : EvaluatorPrintBindings env.toEvaluatorRuntime printer)
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : RawRecordCertifiedEvlisCost metadata ceiling st expression environment out result events cost before after) :
    RawRecordEvaluationSimulation env.toEvaluatorRuntime bounds b st out before after result events cost ceiling (evaluationCall 17 expression environment) := by
  refine RawRecordCertifiedEvlisCost.rec
    (motive_1:=fun st expression environment out result events cost before after _=>RawRecordEvaluationSimulation env.toEvaluatorRuntime bounds b st out before after result events cost ceiling (evaluationCall 22 expression environment))
    (motive_2:=fun st expression environment out result events cost before after _=>RawRecordEvaluationSimulation env.toEvaluatorRuntime bounds b st out before after result events cost ceiling (evaluationCall 17 expression environment))
    (motive_3:=fun st expression environment out result events cost before after _=>RawRecordEvaluationSimulation env.toEvaluatorRuntime bounds b st out before after result events cost ceiling (evaluationCall 18 expression environment))
    (motive_4:=fun st function arguments environment out result events cost before after _=>RawRecordEvaluationSimulation env.toEvaluatorRuntime bounds b st out before after result events cost ceiling (applyCall function arguments environment))
    ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_ source
  · intro st environment names resources
    exact raw_uniform_eval_nil env.toEvaluatorRuntime bounds b names st environment ceiling
  · intro lookupCost st symbol environment result names different lookup encoded resources
    exact raw_uniform_symbol env.toEvaluatorRuntime bounds b names st symbol environment result lookupCost
      ceiling different lookup encoded
  · intro st address arguments environment value rest names found valueFound resources
    exact raw_uniform_quote env.toEvaluatorRuntime bounds b names (rawPrimitiveEffects metadata)
      st address environment arguments value rest ceiling found valueFound
  · intro childCost st out address clauses environment result events before after found child resources ih
    exact raw_evaluation_conditional env.toEvaluatorRuntime bounds b before after st out address clauses environment result
      events childCost ceiling found ih
  · intro firstCost gcCost secondCost st st1 st2 address function arguments environment values result firstEvents secondEvents
      heap next root before middle after found notQuote notCond firstSource secondSource gcSource compatibility resources firstIH secondIH
    obtain ⟨v,represented,capacity⟩:=compatibility.copy
    simpa only [Nat.add_assoc] using raw_evaluation_ordinary_pointer_bounds env.toEvaluatorRuntime bounds b
      profile maximum collectorAddress collectorBinding collectorClosure before middle after st st1 st2
      function arguments environment values result root heap next firstEvents secondEvents firstCost secondCost gcCost ceiling
      (raw_record_named_evlis_source_trace (raw_record_certified_evlis_cost_erases firstSource))
      (raw_record_named_apply_source_trace (raw_record_certified_apply_cost_erases secondSource))
      compatibility.collected gcSource compatibility.children compatibility.markBound v represented capacity
      resources.heap firstIH secondIH address found notQuote notCond
  · intro st environment names resources
    exact raw_uniform_evlis_nil env.toEvaluatorRuntime bounds b names st environment ceiling
  · intro firstCost secondCost st st1 st2 arguments expression savedTail environment value values ev1 ev2 before middle after
      different found headSource tailSource resources headIH tailIH
    exact raw_evaluation_evlis_cons env.toEvaluatorRuntime bounds b (rawPrimitiveEffects metadata) before middle after st st1 st2
      arguments expression savedTail environment value values ev1 ev2 firstCost secondCost ceiling different found
      (raw_record_named_eval_original (raw_record_certified_eval_cost_erases headSource))
      (raw_record_named_evlis_original (raw_record_certified_evlis_cost_erases tailSource))
      (raw_record_named_eval_source_trace (raw_record_certified_eval_cost_erases headSource)) resources.heap headIH tailIH
  · intro firstCost secondCost st st1 st2 clauses clause rest test payload environment predicate currentClause currentRest ignored
      bodyTail body bodyRest result ev1 ev2 before middle after node found predicateSource different current clauseFound bodyFound
      bodySource resources predicateIH bodyIH
    exact raw_evaluation_evcon_selected env bounds b before middle after st st1 st2 clauses environment clause rest
      test payload predicate currentClause currentRest ignored bodyTail body bodyRest result ev1 ev2 firstCost secondCost ceiling
      node found (raw_record_named_eval_source_trace (raw_record_certified_eval_cost_erases predicateSource)) different current clauseFound bodyFound predicateIH bodyIH
  · intro firstCost secondCost st st1 st2 clauses clause rest test payload environment ignored tail result ev1 ev2 before middle after
      node found predicateSource current tailSource resources predicateIH tailIH
    exact raw_evaluation_evcon_skipped env bounds b before middle after st st1 st2 clauses environment clause rest
      test payload ignored tail result ev1 ev2 firstCost secondCost ceiling node found
      (raw_record_named_eval_source_trace (raw_record_certified_eval_cost_erases predicateSource)) current predicateIH tailIH
  · intro bindingCost childCost st st1 st2 address arguments environment tag functionTail parameters savedBodyTail ignored bodyTail body
      rest extended result events before after found tailFound binding current bodyFound childSource bindingBound encoded resources ih
    exact raw_evaluation_anonymous_simulation env.toEvaluatorRuntime bounds b before after st st2 st1 address
      arguments environment tag functionTail parameters savedBodyTail extended ignored bodyTail body rest result events
      bindingCost childCost ceiling found tailFound binding current bodyFound bindingBound encoded ih
  · intro childCost lookupCost st out symbol arguments environment function result events before after kind lookup childSource encoded resources ih
    exact raw_evaluation_resolve_simulation env.toEvaluatorRuntime bounds b before after st out symbol arguments environment
      function result events lookupCost childCost ceiling lookup kind encoded ih
  · intro st symbol arguments environment p tail q rest names kind found secondFound resources
    exact raw_uniform_apply_eq env.toEvaluatorRuntime bounds b names st symbol arguments environment p tail q rest ceiling kind found secondFound
  · intro st symbol arguments environment p tail q rest names kind found secondFound resources
    exact raw_uniform_apply_cons env.toEvaluatorRuntime bounds b names st symbol arguments environment p tail q rest ceiling kind found secondFound resources.heap
  · intro st symbol arguments environment p rest names kind found resources
    exact raw_uniform_apply_atom env.toEvaluatorRuntime bounds b names st symbol arguments environment p rest ceiling kind found
  · intro st symbol arguments environment p rest x y names kind found field resources
    exact raw_uniform_apply_car env.toEvaluatorRuntime bounds b names st symbol arguments environment p rest x y ceiling kind found field
  · intro st symbol arguments environment p rest x y names kind found field resources
    exact raw_uniform_apply_cdr env.toEvaluatorRuntime bounds b names st symbol arguments environment p rest x y ceiling kind found field
  · intro primitiveCost st out symbol arguments environment p rest result events before after kind found read resources
    intro fuel steps pending hits s m caller w dynamic inputs
    simpa only [Nat.add_comm] using raw_record_named_source_read_simulation env.toEvaluatorRuntime bounds b read kind found ceiling
      fuel steps pending hits s m caller w dynamic (by simpa only [Nat.add_comm] using inputs) resources.heap resources.atoms
  · intro primitiveCost st out symbol arguments environment p rest result events before after kind found print window resources
    intro fuel steps pending hits s m caller w dynamic inputs
    simpa only [Nat.add_comm] using raw_record_named_source_print_result_bounded env.toEvaluatorRuntime bounds b printer printerBindings print kind found ceiling
      fuel steps pending hits s m caller w dynamic (by simpa only [Nat.add_comm] using inputs) window

/-- All recursive IHs are discharged by the FOUR source recursors. The conclusion
is conditional on explicit SOURCE certificates and concrete instance bindings;
this theorem does not establish original-scope annotation or certificate completeness. -/
theorem raw_record_certified_evcon_simulation (env : CurrentEvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (metadata : PrimitiveSourceMetadata) (ceiling : EvaluationCeiling)
    (profile : EvaluatorCopyProfile env.toEvaluatorRuntime) (maximum : profile.runtime.maxPages=bounds.maxPages)
    (collectorAddress : Nat) (collectorBinding : profile.runtime.inst.funcs[16]?=some collectorAddress)
    (collectorClosure : profile.runtime.funcs[collectorAddress]?=some
      (.funcNative profile.runtime.inst (.tf [.i32,.i32] [.i32]) [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body))
    (printer : ListRuntime) (printerBindings : EvaluatorPrintBindings env.toEvaluatorRuntime printer)
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : RawRecordCertifiedEvconCost metadata ceiling st expression environment out result events cost before after) :
    RawRecordEvaluationSimulation env.toEvaluatorRuntime bounds b st out before after result events cost ceiling (evaluationCall 18 expression environment) := by
  refine RawRecordCertifiedEvconCost.rec
    (motive_1:=fun st expression environment out result events cost before after _=>RawRecordEvaluationSimulation env.toEvaluatorRuntime bounds b st out before after result events cost ceiling (evaluationCall 22 expression environment))
    (motive_2:=fun st expression environment out result events cost before after _=>RawRecordEvaluationSimulation env.toEvaluatorRuntime bounds b st out before after result events cost ceiling (evaluationCall 17 expression environment))
    (motive_3:=fun st expression environment out result events cost before after _=>RawRecordEvaluationSimulation env.toEvaluatorRuntime bounds b st out before after result events cost ceiling (evaluationCall 18 expression environment))
    (motive_4:=fun st function arguments environment out result events cost before after _=>RawRecordEvaluationSimulation env.toEvaluatorRuntime bounds b st out before after result events cost ceiling (applyCall function arguments environment))
    ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_ source
  · intro st environment names resources
    exact raw_uniform_eval_nil env.toEvaluatorRuntime bounds b names st environment ceiling
  · intro lookupCost st symbol environment result names different lookup encoded resources
    exact raw_uniform_symbol env.toEvaluatorRuntime bounds b names st symbol environment result lookupCost
      ceiling different lookup encoded
  · intro st address arguments environment value rest names found valueFound resources
    exact raw_uniform_quote env.toEvaluatorRuntime bounds b names (rawPrimitiveEffects metadata)
      st address environment arguments value rest ceiling found valueFound
  · intro childCost st out address clauses environment result events before after found child resources ih
    exact raw_evaluation_conditional env.toEvaluatorRuntime bounds b before after st out address clauses environment result
      events childCost ceiling found ih
  · intro firstCost gcCost secondCost st st1 st2 address function arguments environment values result firstEvents secondEvents
      heap next root before middle after found notQuote notCond firstSource secondSource gcSource compatibility resources firstIH secondIH
    obtain ⟨v,represented,capacity⟩:=compatibility.copy
    simpa only [Nat.add_assoc] using raw_evaluation_ordinary_pointer_bounds env.toEvaluatorRuntime bounds b
      profile maximum collectorAddress collectorBinding collectorClosure before middle after st st1 st2
      function arguments environment values result root heap next firstEvents secondEvents firstCost secondCost gcCost ceiling
      (raw_record_named_evlis_source_trace (raw_record_certified_evlis_cost_erases firstSource))
      (raw_record_named_apply_source_trace (raw_record_certified_apply_cost_erases secondSource))
      compatibility.collected gcSource compatibility.children compatibility.markBound v represented capacity
      resources.heap firstIH secondIH address found notQuote notCond
  · intro st environment names resources
    exact raw_uniform_evlis_nil env.toEvaluatorRuntime bounds b names st environment ceiling
  · intro firstCost secondCost st st1 st2 arguments expression savedTail environment value values ev1 ev2 before middle after
      different found headSource tailSource resources headIH tailIH
    exact raw_evaluation_evlis_cons env.toEvaluatorRuntime bounds b (rawPrimitiveEffects metadata) before middle after st st1 st2
      arguments expression savedTail environment value values ev1 ev2 firstCost secondCost ceiling different found
      (raw_record_named_eval_original (raw_record_certified_eval_cost_erases headSource))
      (raw_record_named_evlis_original (raw_record_certified_evlis_cost_erases tailSource))
      (raw_record_named_eval_source_trace (raw_record_certified_eval_cost_erases headSource)) resources.heap headIH tailIH
  · intro firstCost secondCost st st1 st2 clauses clause rest test payload environment predicate currentClause currentRest ignored
      bodyTail body bodyRest result ev1 ev2 before middle after node found predicateSource different current clauseFound bodyFound
      bodySource resources predicateIH bodyIH
    exact raw_evaluation_evcon_selected env bounds b before middle after st st1 st2 clauses environment clause rest
      test payload predicate currentClause currentRest ignored bodyTail body bodyRest result ev1 ev2 firstCost secondCost ceiling
      node found (raw_record_named_eval_source_trace (raw_record_certified_eval_cost_erases predicateSource)) different current clauseFound bodyFound predicateIH bodyIH
  · intro firstCost secondCost st st1 st2 clauses clause rest test payload environment ignored tail result ev1 ev2 before middle after
      node found predicateSource current tailSource resources predicateIH tailIH
    exact raw_evaluation_evcon_skipped env bounds b before middle after st st1 st2 clauses environment clause rest
      test payload ignored tail result ev1 ev2 firstCost secondCost ceiling node found
      (raw_record_named_eval_source_trace (raw_record_certified_eval_cost_erases predicateSource)) current predicateIH tailIH
  · intro bindingCost childCost st st1 st2 address arguments environment tag functionTail parameters savedBodyTail ignored bodyTail body
      rest extended result events before after found tailFound binding current bodyFound childSource bindingBound encoded resources ih
    exact raw_evaluation_anonymous_simulation env.toEvaluatorRuntime bounds b before after st st2 st1 address
      arguments environment tag functionTail parameters savedBodyTail extended ignored bodyTail body rest result events
      bindingCost childCost ceiling found tailFound binding current bodyFound bindingBound encoded ih
  · intro childCost lookupCost st out symbol arguments environment function result events before after kind lookup childSource encoded resources ih
    exact raw_evaluation_resolve_simulation env.toEvaluatorRuntime bounds b before after st out symbol arguments environment
      function result events lookupCost childCost ceiling lookup kind encoded ih
  · intro st symbol arguments environment p tail q rest names kind found secondFound resources
    exact raw_uniform_apply_eq env.toEvaluatorRuntime bounds b names st symbol arguments environment p tail q rest ceiling kind found secondFound
  · intro st symbol arguments environment p tail q rest names kind found secondFound resources
    exact raw_uniform_apply_cons env.toEvaluatorRuntime bounds b names st symbol arguments environment p tail q rest ceiling kind found secondFound resources.heap
  · intro st symbol arguments environment p rest names kind found resources
    exact raw_uniform_apply_atom env.toEvaluatorRuntime bounds b names st symbol arguments environment p rest ceiling kind found
  · intro st symbol arguments environment p rest x y names kind found field resources
    exact raw_uniform_apply_car env.toEvaluatorRuntime bounds b names st symbol arguments environment p rest x y ceiling kind found field
  · intro st symbol arguments environment p rest x y names kind found field resources
    exact raw_uniform_apply_cdr env.toEvaluatorRuntime bounds b names st symbol arguments environment p rest x y ceiling kind found field
  · intro primitiveCost st out symbol arguments environment p rest result events before after kind found read resources
    intro fuel steps pending hits s m caller w dynamic inputs
    simpa only [Nat.add_comm] using raw_record_named_source_read_simulation env.toEvaluatorRuntime bounds b read kind found ceiling
      fuel steps pending hits s m caller w dynamic (by simpa only [Nat.add_comm] using inputs) resources.heap resources.atoms
  · intro primitiveCost st out symbol arguments environment p rest result events before after kind found print window resources
    intro fuel steps pending hits s m caller w dynamic inputs
    simpa only [Nat.add_comm] using raw_record_named_source_print_result_bounded env.toEvaluatorRuntime bounds b printer printerBindings print kind found ceiling
      fuel steps pending hits s m caller w dynamic (by simpa only [Nat.add_comm] using inputs) window

/-- All recursive IHs are discharged by the FOUR source recursors. The conclusion
is conditional on explicit SOURCE certificates and concrete instance bindings;
this theorem does not establish original-scope annotation or certificate completeness. -/
theorem raw_record_certified_apply_simulation (env : CurrentEvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (metadata : PrimitiveSourceMetadata) (ceiling : EvaluationCeiling)
    (profile : EvaluatorCopyProfile env.toEvaluatorRuntime) (maximum : profile.runtime.maxPages=bounds.maxPages)
    (collectorAddress : Nat) (collectorBinding : profile.runtime.inst.funcs[16]?=some collectorAddress)
    (collectorClosure : profile.runtime.funcs[collectorAddress]?=some
      (.funcNative profile.runtime.inst (.tf [.i32,.i32] [.i32]) [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body))
    (printer : ListRuntime) (printerBindings : EvaluatorPrintBindings env.toEvaluatorRuntime printer)
    {st out : AssemblyLisp.EvalState} {function arguments environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : RawRecordCertifiedApplyCost metadata ceiling st function arguments environment out result events cost before after) :
    RawRecordEvaluationSimulation env.toEvaluatorRuntime bounds b st out before after result events cost ceiling (applyCall function arguments environment) := by
  refine RawRecordCertifiedApplyCost.rec
    (motive_1:=fun st expression environment out result events cost before after _=>RawRecordEvaluationSimulation env.toEvaluatorRuntime bounds b st out before after result events cost ceiling (evaluationCall 22 expression environment))
    (motive_2:=fun st expression environment out result events cost before after _=>RawRecordEvaluationSimulation env.toEvaluatorRuntime bounds b st out before after result events cost ceiling (evaluationCall 17 expression environment))
    (motive_3:=fun st expression environment out result events cost before after _=>RawRecordEvaluationSimulation env.toEvaluatorRuntime bounds b st out before after result events cost ceiling (evaluationCall 18 expression environment))
    (motive_4:=fun st function arguments environment out result events cost before after _=>RawRecordEvaluationSimulation env.toEvaluatorRuntime bounds b st out before after result events cost ceiling (applyCall function arguments environment))
    ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_ source
  · intro st environment names resources
    exact raw_uniform_eval_nil env.toEvaluatorRuntime bounds b names st environment ceiling
  · intro lookupCost st symbol environment result names different lookup encoded resources
    exact raw_uniform_symbol env.toEvaluatorRuntime bounds b names st symbol environment result lookupCost
      ceiling different lookup encoded
  · intro st address arguments environment value rest names found valueFound resources
    exact raw_uniform_quote env.toEvaluatorRuntime bounds b names (rawPrimitiveEffects metadata)
      st address environment arguments value rest ceiling found valueFound
  · intro childCost st out address clauses environment result events before after found child resources ih
    exact raw_evaluation_conditional env.toEvaluatorRuntime bounds b before after st out address clauses environment result
      events childCost ceiling found ih
  · intro firstCost gcCost secondCost st st1 st2 address function arguments environment values result firstEvents secondEvents
      heap next root before middle after found notQuote notCond firstSource secondSource gcSource compatibility resources firstIH secondIH
    obtain ⟨v,represented,capacity⟩:=compatibility.copy
    simpa only [Nat.add_assoc] using raw_evaluation_ordinary_pointer_bounds env.toEvaluatorRuntime bounds b
      profile maximum collectorAddress collectorBinding collectorClosure before middle after st st1 st2
      function arguments environment values result root heap next firstEvents secondEvents firstCost secondCost gcCost ceiling
      (raw_record_named_evlis_source_trace (raw_record_certified_evlis_cost_erases firstSource))
      (raw_record_named_apply_source_trace (raw_record_certified_apply_cost_erases secondSource))
      compatibility.collected gcSource compatibility.children compatibility.markBound v represented capacity
      resources.heap firstIH secondIH address found notQuote notCond
  · intro st environment names resources
    exact raw_uniform_evlis_nil env.toEvaluatorRuntime bounds b names st environment ceiling
  · intro firstCost secondCost st st1 st2 arguments expression savedTail environment value values ev1 ev2 before middle after
      different found headSource tailSource resources headIH tailIH
    exact raw_evaluation_evlis_cons env.toEvaluatorRuntime bounds b (rawPrimitiveEffects metadata) before middle after st st1 st2
      arguments expression savedTail environment value values ev1 ev2 firstCost secondCost ceiling different found
      (raw_record_named_eval_original (raw_record_certified_eval_cost_erases headSource))
      (raw_record_named_evlis_original (raw_record_certified_evlis_cost_erases tailSource))
      (raw_record_named_eval_source_trace (raw_record_certified_eval_cost_erases headSource)) resources.heap headIH tailIH
  · intro firstCost secondCost st st1 st2 clauses clause rest test payload environment predicate currentClause currentRest ignored
      bodyTail body bodyRest result ev1 ev2 before middle after node found predicateSource different current clauseFound bodyFound
      bodySource resources predicateIH bodyIH
    exact raw_evaluation_evcon_selected env bounds b before middle after st st1 st2 clauses environment clause rest
      test payload predicate currentClause currentRest ignored bodyTail body bodyRest result ev1 ev2 firstCost secondCost ceiling
      node found (raw_record_named_eval_source_trace (raw_record_certified_eval_cost_erases predicateSource)) different current clauseFound bodyFound predicateIH bodyIH
  · intro firstCost secondCost st st1 st2 clauses clause rest test payload environment ignored tail result ev1 ev2 before middle after
      node found predicateSource current tailSource resources predicateIH tailIH
    exact raw_evaluation_evcon_skipped env bounds b before middle after st st1 st2 clauses environment clause rest
      test payload ignored tail result ev1 ev2 firstCost secondCost ceiling node found
      (raw_record_named_eval_source_trace (raw_record_certified_eval_cost_erases predicateSource)) current predicateIH tailIH
  · intro bindingCost childCost st st1 st2 address arguments environment tag functionTail parameters savedBodyTail ignored bodyTail body
      rest extended result events before after found tailFound binding current bodyFound childSource bindingBound encoded resources ih
    exact raw_evaluation_anonymous_simulation env.toEvaluatorRuntime bounds b before after st st2 st1 address
      arguments environment tag functionTail parameters savedBodyTail extended ignored bodyTail body rest result events
      bindingCost childCost ceiling found tailFound binding current bodyFound bindingBound encoded ih
  · intro childCost lookupCost st out symbol arguments environment function result events before after kind lookup childSource encoded resources ih
    exact raw_evaluation_resolve_simulation env.toEvaluatorRuntime bounds b before after st out symbol arguments environment
      function result events lookupCost childCost ceiling lookup kind encoded ih
  · intro st symbol arguments environment p tail q rest names kind found secondFound resources
    exact raw_uniform_apply_eq env.toEvaluatorRuntime bounds b names st symbol arguments environment p tail q rest ceiling kind found secondFound
  · intro st symbol arguments environment p tail q rest names kind found secondFound resources
    exact raw_uniform_apply_cons env.toEvaluatorRuntime bounds b names st symbol arguments environment p tail q rest ceiling kind found secondFound resources.heap
  · intro st symbol arguments environment p rest names kind found resources
    exact raw_uniform_apply_atom env.toEvaluatorRuntime bounds b names st symbol arguments environment p rest ceiling kind found
  · intro st symbol arguments environment p rest x y names kind found field resources
    exact raw_uniform_apply_car env.toEvaluatorRuntime bounds b names st symbol arguments environment p rest x y ceiling kind found field
  · intro st symbol arguments environment p rest x y names kind found field resources
    exact raw_uniform_apply_cdr env.toEvaluatorRuntime bounds b names st symbol arguments environment p rest x y ceiling kind found field
  · intro primitiveCost st out symbol arguments environment p rest result events before after kind found read resources
    intro fuel steps pending hits s m caller w dynamic inputs
    simpa only [Nat.add_comm] using raw_record_named_source_read_simulation env.toEvaluatorRuntime bounds b read kind found ceiling
      fuel steps pending hits s m caller w dynamic (by simpa only [Nat.add_comm] using inputs) resources.heap resources.atoms
  · intro primitiveCost st out symbol arguments environment p rest result events before after kind found print window resources
    intro fuel steps pending hits s m caller w dynamic inputs
    simpa only [Nat.add_comm] using raw_record_named_source_print_result_bounded env.toEvaluatorRuntime bounds b printer printerBindings print kind found ceiling
      fuel steps pending hits s m caller w dynamic (by simpa only [Nat.add_comm] using inputs) window

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.raw_record_certified_eval_simulation
#print axioms SectorLisp.WasmBridge.RepairedReader.raw_record_certified_evlis_simulation
#print axioms SectorLisp.WasmBridge.RepairedReader.raw_record_certified_evcon_simulation
#print axioms SectorLisp.WasmBridge.RepairedReader.raw_record_certified_apply_simulation
