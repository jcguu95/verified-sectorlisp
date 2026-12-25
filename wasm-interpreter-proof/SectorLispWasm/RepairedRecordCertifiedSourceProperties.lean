import SectorLispWasm.RepairedRecordCertifiedSourceCost
import SectorLispWasm.RepairedRecordNamedSourceProperties

namespace SectorLisp.WasmBridge
open SlispCompiler.Wasm

/-- Erase source-only resources/representation/GC certificates to the EXACT
annotated source relation. This proves no source certificate existence/completeness. -/
theorem record_certified_eval_cost_erases {metadata : PrimitiveSourceMetadata} {ceiling : EvaluationCeiling}
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : RecordCertifiedEvalCost metadata ceiling st expression environment out result events cost before after) : RecordNamedEvalCost metadata st expression environment out result events cost before after := by
  refine RecordCertifiedEvalCost.rec
    (motive_1:=fun st expression environment out result events cost before after _=>RecordNamedEvalCost metadata st expression environment out result events cost before after)
    (motive_2:=fun st expression environment out result events cost before after _=>RecordNamedEvlisCost metadata st expression environment out result events cost before after)
    (motive_3:=fun st expression environment out result events cost before after _=>RecordNamedEvconCost metadata st expression environment out result events cost before after)
    (motive_4:=fun st function arguments environment out result events cost before after _=>RecordNamedApplyCost metadata st function arguments environment out result events cost before after)
    ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_ source
  · intros
    exact RecordNamedEvalCost.nil _ _ _
  · intros
    apply RecordNamedEvalCost.symbol <;> assumption
  · intros
    apply RecordNamedEvalCost.quoted <;> assumption
  · intros
    apply RecordNamedEvalCost.conditional <;> assumption
  · intros
    apply RecordNamedEvalCost.application <;> assumption
  · intros
    exact RecordNamedEvlisCost.nil _ _ _
  · intros
    apply RecordNamedEvlisCost.cons <;> assumption
  · intros
    apply RecordNamedEvconCost.selected <;> assumption
  · intros
    apply RecordNamedEvconCost.skipped <;> assumption
  · intros
    apply RecordNamedApplyCost.anonymous <;> assumption
  · intros
    apply RecordNamedApplyCost.resolve <;> assumption
  · intros
    apply RecordNamedApplyCost.eq <;> assumption
  · intros
    apply RecordNamedApplyCost.cons <;> assumption
  · intros
    apply RecordNamedApplyCost.atom <;> assumption
  · intros
    apply RecordNamedApplyCost.car <;> assumption
  · intros
    apply RecordNamedApplyCost.cdr <;> assumption
  · intros
    apply RecordNamedApplyCost.read <;> assumption
  · intros
    apply RecordNamedApplyCost.print <;> assumption

/-- Every certified source node exposes its own source final capacities. -/
theorem record_certified_eval_resources {metadata : PrimitiveSourceMetadata} {ceiling : EvaluationCeiling}
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : RecordCertifiedEvalCost metadata ceiling st expression environment out result events cost before after) : SourceNodeResources ceiling out after := by
  cases source <;> assumption

/-- Certified source semantics erase to the corrected READ source relation; no full interpreter or original-scope completeness claim is made. -/
theorem record_certified_eval_original {metadata : PrimitiveSourceMetadata} {ceiling : EvaluationCeiling}
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : RecordCertifiedEvalCost metadata ceiling st expression environment out result events cost before after) : AssemblyLisp.Eval (recordPrimitiveEffects metadata) st expression environment out result events :=
  record_named_eval_original (record_certified_eval_cost_erases source)

/-- Erase source-only resources/representation/GC certificates to the EXACT
annotated source relation. This proves no source certificate existence/completeness. -/
theorem record_certified_evlis_cost_erases {metadata : PrimitiveSourceMetadata} {ceiling : EvaluationCeiling}
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : RecordCertifiedEvlisCost metadata ceiling st expression environment out result events cost before after) : RecordNamedEvlisCost metadata st expression environment out result events cost before after := by
  refine RecordCertifiedEvlisCost.rec
    (motive_1:=fun st expression environment out result events cost before after _=>RecordNamedEvalCost metadata st expression environment out result events cost before after)
    (motive_2:=fun st expression environment out result events cost before after _=>RecordNamedEvlisCost metadata st expression environment out result events cost before after)
    (motive_3:=fun st expression environment out result events cost before after _=>RecordNamedEvconCost metadata st expression environment out result events cost before after)
    (motive_4:=fun st function arguments environment out result events cost before after _=>RecordNamedApplyCost metadata st function arguments environment out result events cost before after)
    ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_ source
  · intros
    exact RecordNamedEvalCost.nil _ _ _
  · intros
    apply RecordNamedEvalCost.symbol <;> assumption
  · intros
    apply RecordNamedEvalCost.quoted <;> assumption
  · intros
    apply RecordNamedEvalCost.conditional <;> assumption
  · intros
    apply RecordNamedEvalCost.application <;> assumption
  · intros
    exact RecordNamedEvlisCost.nil _ _ _
  · intros
    apply RecordNamedEvlisCost.cons <;> assumption
  · intros
    apply RecordNamedEvconCost.selected <;> assumption
  · intros
    apply RecordNamedEvconCost.skipped <;> assumption
  · intros
    apply RecordNamedApplyCost.anonymous <;> assumption
  · intros
    apply RecordNamedApplyCost.resolve <;> assumption
  · intros
    apply RecordNamedApplyCost.eq <;> assumption
  · intros
    apply RecordNamedApplyCost.cons <;> assumption
  · intros
    apply RecordNamedApplyCost.atom <;> assumption
  · intros
    apply RecordNamedApplyCost.car <;> assumption
  · intros
    apply RecordNamedApplyCost.cdr <;> assumption
  · intros
    apply RecordNamedApplyCost.read <;> assumption
  · intros
    apply RecordNamedApplyCost.print <;> assumption

/-- Every certified source node exposes its own source final capacities. -/
theorem record_certified_evlis_resources {metadata : PrimitiveSourceMetadata} {ceiling : EvaluationCeiling}
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : RecordCertifiedEvlisCost metadata ceiling st expression environment out result events cost before after) : SourceNodeResources ceiling out after := by
  cases source <;> assumption

/-- Certified source semantics erase to the corrected READ source relation; no full interpreter or original-scope completeness claim is made. -/
theorem record_certified_evlis_original {metadata : PrimitiveSourceMetadata} {ceiling : EvaluationCeiling}
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : RecordCertifiedEvlisCost metadata ceiling st expression environment out result events cost before after) : AssemblyLisp.Evlis (recordPrimitiveEffects metadata) st expression environment out result events :=
  record_named_evlis_original (record_certified_evlis_cost_erases source)

/-- Erase source-only resources/representation/GC certificates to the EXACT
annotated source relation. This proves no source certificate existence/completeness. -/
theorem record_certified_evcon_cost_erases {metadata : PrimitiveSourceMetadata} {ceiling : EvaluationCeiling}
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : RecordCertifiedEvconCost metadata ceiling st expression environment out result events cost before after) : RecordNamedEvconCost metadata st expression environment out result events cost before after := by
  refine RecordCertifiedEvconCost.rec
    (motive_1:=fun st expression environment out result events cost before after _=>RecordNamedEvalCost metadata st expression environment out result events cost before after)
    (motive_2:=fun st expression environment out result events cost before after _=>RecordNamedEvlisCost metadata st expression environment out result events cost before after)
    (motive_3:=fun st expression environment out result events cost before after _=>RecordNamedEvconCost metadata st expression environment out result events cost before after)
    (motive_4:=fun st function arguments environment out result events cost before after _=>RecordNamedApplyCost metadata st function arguments environment out result events cost before after)
    ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_ source
  · intros
    exact RecordNamedEvalCost.nil _ _ _
  · intros
    apply RecordNamedEvalCost.symbol <;> assumption
  · intros
    apply RecordNamedEvalCost.quoted <;> assumption
  · intros
    apply RecordNamedEvalCost.conditional <;> assumption
  · intros
    apply RecordNamedEvalCost.application <;> assumption
  · intros
    exact RecordNamedEvlisCost.nil _ _ _
  · intros
    apply RecordNamedEvlisCost.cons <;> assumption
  · intros
    apply RecordNamedEvconCost.selected <;> assumption
  · intros
    apply RecordNamedEvconCost.skipped <;> assumption
  · intros
    apply RecordNamedApplyCost.anonymous <;> assumption
  · intros
    apply RecordNamedApplyCost.resolve <;> assumption
  · intros
    apply RecordNamedApplyCost.eq <;> assumption
  · intros
    apply RecordNamedApplyCost.cons <;> assumption
  · intros
    apply RecordNamedApplyCost.atom <;> assumption
  · intros
    apply RecordNamedApplyCost.car <;> assumption
  · intros
    apply RecordNamedApplyCost.cdr <;> assumption
  · intros
    apply RecordNamedApplyCost.read <;> assumption
  · intros
    apply RecordNamedApplyCost.print <;> assumption

/-- Every certified source node exposes its own source final capacities. -/
theorem record_certified_evcon_resources {metadata : PrimitiveSourceMetadata} {ceiling : EvaluationCeiling}
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : RecordCertifiedEvconCost metadata ceiling st expression environment out result events cost before after) : SourceNodeResources ceiling out after := by
  cases source <;> assumption

/-- Certified source semantics erase to the corrected READ source relation; no full interpreter or original-scope completeness claim is made. -/
theorem record_certified_evcon_original {metadata : PrimitiveSourceMetadata} {ceiling : EvaluationCeiling}
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : RecordCertifiedEvconCost metadata ceiling st expression environment out result events cost before after) : AssemblyLisp.Evcon (recordPrimitiveEffects metadata) st expression environment out result events :=
  record_named_evcon_original (record_certified_evcon_cost_erases source)

/-- Erase source-only resources/representation/GC certificates to the EXACT
annotated source relation. This proves no source certificate existence/completeness. -/
theorem record_certified_apply_cost_erases {metadata : PrimitiveSourceMetadata} {ceiling : EvaluationCeiling}
    {st out : AssemblyLisp.EvalState} {function arguments environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : RecordCertifiedApplyCost metadata ceiling st function arguments environment out result events cost before after) : RecordNamedApplyCost metadata st function arguments environment out result events cost before after := by
  refine RecordCertifiedApplyCost.rec
    (motive_1:=fun st expression environment out result events cost before after _=>RecordNamedEvalCost metadata st expression environment out result events cost before after)
    (motive_2:=fun st expression environment out result events cost before after _=>RecordNamedEvlisCost metadata st expression environment out result events cost before after)
    (motive_3:=fun st expression environment out result events cost before after _=>RecordNamedEvconCost metadata st expression environment out result events cost before after)
    (motive_4:=fun st function arguments environment out result events cost before after _=>RecordNamedApplyCost metadata st function arguments environment out result events cost before after)
    ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_ source
  · intros
    exact RecordNamedEvalCost.nil _ _ _
  · intros
    apply RecordNamedEvalCost.symbol <;> assumption
  · intros
    apply RecordNamedEvalCost.quoted <;> assumption
  · intros
    apply RecordNamedEvalCost.conditional <;> assumption
  · intros
    apply RecordNamedEvalCost.application <;> assumption
  · intros
    exact RecordNamedEvlisCost.nil _ _ _
  · intros
    apply RecordNamedEvlisCost.cons <;> assumption
  · intros
    apply RecordNamedEvconCost.selected <;> assumption
  · intros
    apply RecordNamedEvconCost.skipped <;> assumption
  · intros
    apply RecordNamedApplyCost.anonymous <;> assumption
  · intros
    apply RecordNamedApplyCost.resolve <;> assumption
  · intros
    apply RecordNamedApplyCost.eq <;> assumption
  · intros
    apply RecordNamedApplyCost.cons <;> assumption
  · intros
    apply RecordNamedApplyCost.atom <;> assumption
  · intros
    apply RecordNamedApplyCost.car <;> assumption
  · intros
    apply RecordNamedApplyCost.cdr <;> assumption
  · intros
    apply RecordNamedApplyCost.read <;> assumption
  · intros
    apply RecordNamedApplyCost.print <;> assumption

/-- Every certified source node exposes its own source final capacities. -/
theorem record_certified_apply_resources {metadata : PrimitiveSourceMetadata} {ceiling : EvaluationCeiling}
    {st out : AssemblyLisp.EvalState} {function arguments environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : RecordCertifiedApplyCost metadata ceiling st function arguments environment out result events cost before after) : SourceNodeResources ceiling out after := by
  cases source <;> assumption

/-- Certified source semantics erase to the corrected READ source relation; no full interpreter or original-scope completeness claim is made. -/
theorem record_certified_apply_original {metadata : PrimitiveSourceMetadata} {ceiling : EvaluationCeiling}
    {st out : AssemblyLisp.EvalState} {function arguments environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : RecordCertifiedApplyCost metadata ceiling st function arguments environment out result events cost before after) : AssemblyLisp.Apply (recordPrimitiveEffects metadata) st function arguments environment out result events :=
  record_named_apply_original (record_certified_apply_cost_erases source)

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.record_certified_eval_cost_erases
#print axioms SectorLisp.WasmBridge.record_certified_eval_resources
#print axioms SectorLisp.WasmBridge.record_certified_eval_original
#print axioms SectorLisp.WasmBridge.record_certified_evlis_cost_erases
#print axioms SectorLisp.WasmBridge.record_certified_evlis_resources
#print axioms SectorLisp.WasmBridge.record_certified_evlis_original
#print axioms SectorLisp.WasmBridge.record_certified_evcon_cost_erases
#print axioms SectorLisp.WasmBridge.record_certified_evcon_resources
#print axioms SectorLisp.WasmBridge.record_certified_evcon_original
#print axioms SectorLisp.WasmBridge.record_certified_apply_cost_erases
#print axioms SectorLisp.WasmBridge.record_certified_apply_resources
#print axioms SectorLisp.WasmBridge.record_certified_apply_original
