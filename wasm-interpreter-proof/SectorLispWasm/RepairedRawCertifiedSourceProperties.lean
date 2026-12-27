import SectorLispWasm.RepairedRawCertifiedSourceCost
import SectorLispWasm.RepairedRawNamedSourceProperties

namespace SectorLisp.WasmBridge
open RepairedReader
open SlispCompiler.Wasm

/-- Erase source-only resources/representation/GC certificates to the EXACT
annotated source relation. This proves no source certificate existence/completeness. -/
theorem raw_record_certified_eval_cost_erases {metadata : PrimitiveSourceMetadata} {ceiling : EvaluationCeiling}
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : RawRecordCertifiedEvalCost metadata ceiling st expression environment out result events cost before after) : RawRecordNamedEvalCost metadata st expression environment out result events cost before after := by
  refine RawRecordCertifiedEvalCost.rec
    (motive_1:=fun st expression environment out result events cost before after _=>RawRecordNamedEvalCost metadata st expression environment out result events cost before after)
    (motive_2:=fun st expression environment out result events cost before after _=>RawRecordNamedEvlisCost metadata st expression environment out result events cost before after)
    (motive_3:=fun st expression environment out result events cost before after _=>RawRecordNamedEvconCost metadata st expression environment out result events cost before after)
    (motive_4:=fun st function arguments environment out result events cost before after _=>RawRecordNamedApplyCost metadata st function arguments environment out result events cost before after)
    ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_ source
  · intros
    exact RawRecordNamedEvalCost.nil _ _ _
  · intros
    apply RawRecordNamedEvalCost.symbol <;> assumption
  · intros
    apply RawRecordNamedEvalCost.quoted <;> assumption
  · intros
    apply RawRecordNamedEvalCost.conditional <;> assumption
  · intros
    apply RawRecordNamedEvalCost.application <;> assumption
  · intros
    exact RawRecordNamedEvlisCost.nil _ _ _
  · intros
    apply RawRecordNamedEvlisCost.cons <;> assumption
  · intros
    apply RawRecordNamedEvconCost.selected <;> assumption
  · intros
    apply RawRecordNamedEvconCost.skipped <;> assumption
  · intros
    apply RawRecordNamedApplyCost.anonymous <;> assumption
  · intros
    apply RawRecordNamedApplyCost.resolve <;> assumption
  · intros
    apply RawRecordNamedApplyCost.eq <;> assumption
  · intros
    apply RawRecordNamedApplyCost.cons <;> assumption
  · intros
    apply RawRecordNamedApplyCost.atom <;> assumption
  · intros
    apply RawRecordNamedApplyCost.car <;> assumption
  · intros
    apply RawRecordNamedApplyCost.cdr <;> assumption
  · intros
    apply RawRecordNamedApplyCost.read <;> assumption
  · intros
    apply RawRecordNamedApplyCost.print <;> assumption

/-- Every certified source node exposes its own source final capacities. -/
theorem raw_record_certified_eval_resources {metadata : PrimitiveSourceMetadata} {ceiling : EvaluationCeiling}
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : RawRecordCertifiedEvalCost metadata ceiling st expression environment out result events cost before after) : SourceNodeResources ceiling out after := by
  cases source <;> assumption

/-- Certified source semantics erase to the corrected READ source relation; no full interpreter or original-scope completeness claim is made. -/
theorem raw_record_certified_eval_original {metadata : PrimitiveSourceMetadata} {ceiling : EvaluationCeiling}
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : RawRecordCertifiedEvalCost metadata ceiling st expression environment out result events cost before after) : AssemblyLisp.Eval (rawPrimitiveEffects metadata) st expression environment out result events :=
  raw_record_named_eval_original (raw_record_certified_eval_cost_erases source)

/-- Erase source-only resources/representation/GC certificates to the EXACT
annotated source relation. This proves no source certificate existence/completeness. -/
theorem raw_record_certified_evlis_cost_erases {metadata : PrimitiveSourceMetadata} {ceiling : EvaluationCeiling}
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : RawRecordCertifiedEvlisCost metadata ceiling st expression environment out result events cost before after) : RawRecordNamedEvlisCost metadata st expression environment out result events cost before after := by
  refine RawRecordCertifiedEvlisCost.rec
    (motive_1:=fun st expression environment out result events cost before after _=>RawRecordNamedEvalCost metadata st expression environment out result events cost before after)
    (motive_2:=fun st expression environment out result events cost before after _=>RawRecordNamedEvlisCost metadata st expression environment out result events cost before after)
    (motive_3:=fun st expression environment out result events cost before after _=>RawRecordNamedEvconCost metadata st expression environment out result events cost before after)
    (motive_4:=fun st function arguments environment out result events cost before after _=>RawRecordNamedApplyCost metadata st function arguments environment out result events cost before after)
    ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_ source
  · intros
    exact RawRecordNamedEvalCost.nil _ _ _
  · intros
    apply RawRecordNamedEvalCost.symbol <;> assumption
  · intros
    apply RawRecordNamedEvalCost.quoted <;> assumption
  · intros
    apply RawRecordNamedEvalCost.conditional <;> assumption
  · intros
    apply RawRecordNamedEvalCost.application <;> assumption
  · intros
    exact RawRecordNamedEvlisCost.nil _ _ _
  · intros
    apply RawRecordNamedEvlisCost.cons <;> assumption
  · intros
    apply RawRecordNamedEvconCost.selected <;> assumption
  · intros
    apply RawRecordNamedEvconCost.skipped <;> assumption
  · intros
    apply RawRecordNamedApplyCost.anonymous <;> assumption
  · intros
    apply RawRecordNamedApplyCost.resolve <;> assumption
  · intros
    apply RawRecordNamedApplyCost.eq <;> assumption
  · intros
    apply RawRecordNamedApplyCost.cons <;> assumption
  · intros
    apply RawRecordNamedApplyCost.atom <;> assumption
  · intros
    apply RawRecordNamedApplyCost.car <;> assumption
  · intros
    apply RawRecordNamedApplyCost.cdr <;> assumption
  · intros
    apply RawRecordNamedApplyCost.read <;> assumption
  · intros
    apply RawRecordNamedApplyCost.print <;> assumption

/-- Every certified source node exposes its own source final capacities. -/
theorem raw_record_certified_evlis_resources {metadata : PrimitiveSourceMetadata} {ceiling : EvaluationCeiling}
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : RawRecordCertifiedEvlisCost metadata ceiling st expression environment out result events cost before after) : SourceNodeResources ceiling out after := by
  cases source <;> assumption

/-- Certified source semantics erase to the corrected READ source relation; no full interpreter or original-scope completeness claim is made. -/
theorem raw_record_certified_evlis_original {metadata : PrimitiveSourceMetadata} {ceiling : EvaluationCeiling}
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : RawRecordCertifiedEvlisCost metadata ceiling st expression environment out result events cost before after) : AssemblyLisp.Evlis (rawPrimitiveEffects metadata) st expression environment out result events :=
  raw_record_named_evlis_original (raw_record_certified_evlis_cost_erases source)

/-- Erase source-only resources/representation/GC certificates to the EXACT
annotated source relation. This proves no source certificate existence/completeness. -/
theorem raw_record_certified_evcon_cost_erases {metadata : PrimitiveSourceMetadata} {ceiling : EvaluationCeiling}
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : RawRecordCertifiedEvconCost metadata ceiling st expression environment out result events cost before after) : RawRecordNamedEvconCost metadata st expression environment out result events cost before after := by
  refine RawRecordCertifiedEvconCost.rec
    (motive_1:=fun st expression environment out result events cost before after _=>RawRecordNamedEvalCost metadata st expression environment out result events cost before after)
    (motive_2:=fun st expression environment out result events cost before after _=>RawRecordNamedEvlisCost metadata st expression environment out result events cost before after)
    (motive_3:=fun st expression environment out result events cost before after _=>RawRecordNamedEvconCost metadata st expression environment out result events cost before after)
    (motive_4:=fun st function arguments environment out result events cost before after _=>RawRecordNamedApplyCost metadata st function arguments environment out result events cost before after)
    ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_ source
  · intros
    exact RawRecordNamedEvalCost.nil _ _ _
  · intros
    apply RawRecordNamedEvalCost.symbol <;> assumption
  · intros
    apply RawRecordNamedEvalCost.quoted <;> assumption
  · intros
    apply RawRecordNamedEvalCost.conditional <;> assumption
  · intros
    apply RawRecordNamedEvalCost.application <;> assumption
  · intros
    exact RawRecordNamedEvlisCost.nil _ _ _
  · intros
    apply RawRecordNamedEvlisCost.cons <;> assumption
  · intros
    apply RawRecordNamedEvconCost.selected <;> assumption
  · intros
    apply RawRecordNamedEvconCost.skipped <;> assumption
  · intros
    apply RawRecordNamedApplyCost.anonymous <;> assumption
  · intros
    apply RawRecordNamedApplyCost.resolve <;> assumption
  · intros
    apply RawRecordNamedApplyCost.eq <;> assumption
  · intros
    apply RawRecordNamedApplyCost.cons <;> assumption
  · intros
    apply RawRecordNamedApplyCost.atom <;> assumption
  · intros
    apply RawRecordNamedApplyCost.car <;> assumption
  · intros
    apply RawRecordNamedApplyCost.cdr <;> assumption
  · intros
    apply RawRecordNamedApplyCost.read <;> assumption
  · intros
    apply RawRecordNamedApplyCost.print <;> assumption

/-- Every certified source node exposes its own source final capacities. -/
theorem raw_record_certified_evcon_resources {metadata : PrimitiveSourceMetadata} {ceiling : EvaluationCeiling}
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : RawRecordCertifiedEvconCost metadata ceiling st expression environment out result events cost before after) : SourceNodeResources ceiling out after := by
  cases source <;> assumption

/-- Certified source semantics erase to the corrected READ source relation; no full interpreter or original-scope completeness claim is made. -/
theorem raw_record_certified_evcon_original {metadata : PrimitiveSourceMetadata} {ceiling : EvaluationCeiling}
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : RawRecordCertifiedEvconCost metadata ceiling st expression environment out result events cost before after) : AssemblyLisp.Evcon (rawPrimitiveEffects metadata) st expression environment out result events :=
  raw_record_named_evcon_original (raw_record_certified_evcon_cost_erases source)

/-- Erase source-only resources/representation/GC certificates to the EXACT
annotated source relation. This proves no source certificate existence/completeness. -/
theorem raw_record_certified_apply_cost_erases {metadata : PrimitiveSourceMetadata} {ceiling : EvaluationCeiling}
    {st out : AssemblyLisp.EvalState} {function arguments environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : RawRecordCertifiedApplyCost metadata ceiling st function arguments environment out result events cost before after) : RawRecordNamedApplyCost metadata st function arguments environment out result events cost before after := by
  refine RawRecordCertifiedApplyCost.rec
    (motive_1:=fun st expression environment out result events cost before after _=>RawRecordNamedEvalCost metadata st expression environment out result events cost before after)
    (motive_2:=fun st expression environment out result events cost before after _=>RawRecordNamedEvlisCost metadata st expression environment out result events cost before after)
    (motive_3:=fun st expression environment out result events cost before after _=>RawRecordNamedEvconCost metadata st expression environment out result events cost before after)
    (motive_4:=fun st function arguments environment out result events cost before after _=>RawRecordNamedApplyCost metadata st function arguments environment out result events cost before after)
    ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_ source
  · intros
    exact RawRecordNamedEvalCost.nil _ _ _
  · intros
    apply RawRecordNamedEvalCost.symbol <;> assumption
  · intros
    apply RawRecordNamedEvalCost.quoted <;> assumption
  · intros
    apply RawRecordNamedEvalCost.conditional <;> assumption
  · intros
    apply RawRecordNamedEvalCost.application <;> assumption
  · intros
    exact RawRecordNamedEvlisCost.nil _ _ _
  · intros
    apply RawRecordNamedEvlisCost.cons <;> assumption
  · intros
    apply RawRecordNamedEvconCost.selected <;> assumption
  · intros
    apply RawRecordNamedEvconCost.skipped <;> assumption
  · intros
    apply RawRecordNamedApplyCost.anonymous <;> assumption
  · intros
    apply RawRecordNamedApplyCost.resolve <;> assumption
  · intros
    apply RawRecordNamedApplyCost.eq <;> assumption
  · intros
    apply RawRecordNamedApplyCost.cons <;> assumption
  · intros
    apply RawRecordNamedApplyCost.atom <;> assumption
  · intros
    apply RawRecordNamedApplyCost.car <;> assumption
  · intros
    apply RawRecordNamedApplyCost.cdr <;> assumption
  · intros
    apply RawRecordNamedApplyCost.read <;> assumption
  · intros
    apply RawRecordNamedApplyCost.print <;> assumption

/-- Every certified source node exposes its own source final capacities. -/
theorem raw_record_certified_apply_resources {metadata : PrimitiveSourceMetadata} {ceiling : EvaluationCeiling}
    {st out : AssemblyLisp.EvalState} {function arguments environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : RawRecordCertifiedApplyCost metadata ceiling st function arguments environment out result events cost before after) : SourceNodeResources ceiling out after := by
  cases source <;> assumption

/-- Certified source semantics erase to the corrected READ source relation; no full interpreter or original-scope completeness claim is made. -/
theorem raw_record_certified_apply_original {metadata : PrimitiveSourceMetadata} {ceiling : EvaluationCeiling}
    {st out : AssemblyLisp.EvalState} {function arguments environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : RawRecordCertifiedApplyCost metadata ceiling st function arguments environment out result events cost before after) : AssemblyLisp.Apply (rawPrimitiveEffects metadata) st function arguments environment out result events :=
  raw_record_named_apply_original (raw_record_certified_apply_cost_erases source)

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.raw_record_certified_eval_cost_erases
#print axioms SectorLisp.WasmBridge.raw_record_certified_eval_resources
#print axioms SectorLisp.WasmBridge.raw_record_certified_eval_original
#print axioms SectorLisp.WasmBridge.raw_record_certified_evlis_cost_erases
#print axioms SectorLisp.WasmBridge.raw_record_certified_evlis_resources
#print axioms SectorLisp.WasmBridge.raw_record_certified_evlis_original
#print axioms SectorLisp.WasmBridge.raw_record_certified_evcon_cost_erases
#print axioms SectorLisp.WasmBridge.raw_record_certified_evcon_resources
#print axioms SectorLisp.WasmBridge.raw_record_certified_evcon_original
#print axioms SectorLisp.WasmBridge.raw_record_certified_apply_cost_erases
#print axioms SectorLisp.WasmBridge.raw_record_certified_apply_resources
#print axioms SectorLisp.WasmBridge.raw_record_certified_apply_original
