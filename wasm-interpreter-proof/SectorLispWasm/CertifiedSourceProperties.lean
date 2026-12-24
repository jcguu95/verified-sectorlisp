import SectorLispWasm.CertifiedSourceCost

namespace SectorLisp.WasmBridge
open SlispCompiler.Wasm

/-- Erase source-only resources/representation/GC certificates to the EXACT
annotated source relation. This proves no source certificate existence/completeness. -/
theorem certified_eval_cost_erases {metadata : PrimitiveSourceMetadata} {ceiling : EvaluationCeiling}
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : CertifiedEvalCost metadata ceiling st expression environment out result events cost before after) : NamedEvalCost metadata st expression environment out result events cost before after := by
  refine CertifiedEvalCost.rec
    (motive_1:=fun st expression environment out result events cost before after _=>NamedEvalCost metadata st expression environment out result events cost before after)
    (motive_2:=fun st expression environment out result events cost before after _=>NamedEvlisCost metadata st expression environment out result events cost before after)
    (motive_3:=fun st expression environment out result events cost before after _=>NamedEvconCost metadata st expression environment out result events cost before after)
    (motive_4:=fun st function arguments environment out result events cost before after _=>NamedApplyCost metadata st function arguments environment out result events cost before after)
    ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_ source
  · intros
    exact NamedEvalCost.nil _ _ _
  · intros
    apply NamedEvalCost.symbol <;> assumption
  · intros
    apply NamedEvalCost.quoted <;> assumption
  · intros
    apply NamedEvalCost.conditional <;> assumption
  · intros
    apply NamedEvalCost.application <;> assumption
  · intros
    exact NamedEvlisCost.nil _ _ _
  · intros
    apply NamedEvlisCost.cons <;> assumption
  · intros
    apply NamedEvconCost.selected <;> assumption
  · intros
    apply NamedEvconCost.skipped <;> assumption
  · intros
    apply NamedApplyCost.anonymous <;> assumption
  · intros
    apply NamedApplyCost.resolve <;> assumption
  · intros
    apply NamedApplyCost.eq <;> assumption
  · intros
    apply NamedApplyCost.cons <;> assumption
  · intros
    apply NamedApplyCost.atom <;> assumption
  · intros
    apply NamedApplyCost.car <;> assumption
  · intros
    apply NamedApplyCost.cdr <;> assumption
  · intros
    apply NamedApplyCost.read <;> assumption
  · intros
    apply NamedApplyCost.print <;> assumption

/-- Every certified source node exposes its own source final capacities. -/
theorem certified_eval_resources {metadata : PrimitiveSourceMetadata} {ceiling : EvaluationCeiling}
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : CertifiedEvalCost metadata ceiling st expression environment out result events cost before after) : SourceNodeResources ceiling out after := by
  cases source <;> assumption

/-- Certified source semantics still imply the EXACT original specification. -/
theorem certified_eval_original {metadata : PrimitiveSourceMetadata} {ceiling : EvaluationCeiling}
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : CertifiedEvalCost metadata ceiling st expression environment out result events cost before after) : AssemblyLisp.Eval (originalPrimitiveEffects metadata) st expression environment out result events :=
  named_eval_original (certified_eval_cost_erases source)

/-- Erase source-only resources/representation/GC certificates to the EXACT
annotated source relation. This proves no source certificate existence/completeness. -/
theorem certified_evlis_cost_erases {metadata : PrimitiveSourceMetadata} {ceiling : EvaluationCeiling}
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : CertifiedEvlisCost metadata ceiling st expression environment out result events cost before after) : NamedEvlisCost metadata st expression environment out result events cost before after := by
  refine CertifiedEvlisCost.rec
    (motive_1:=fun st expression environment out result events cost before after _=>NamedEvalCost metadata st expression environment out result events cost before after)
    (motive_2:=fun st expression environment out result events cost before after _=>NamedEvlisCost metadata st expression environment out result events cost before after)
    (motive_3:=fun st expression environment out result events cost before after _=>NamedEvconCost metadata st expression environment out result events cost before after)
    (motive_4:=fun st function arguments environment out result events cost before after _=>NamedApplyCost metadata st function arguments environment out result events cost before after)
    ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_ source
  · intros
    exact NamedEvalCost.nil _ _ _
  · intros
    apply NamedEvalCost.symbol <;> assumption
  · intros
    apply NamedEvalCost.quoted <;> assumption
  · intros
    apply NamedEvalCost.conditional <;> assumption
  · intros
    apply NamedEvalCost.application <;> assumption
  · intros
    exact NamedEvlisCost.nil _ _ _
  · intros
    apply NamedEvlisCost.cons <;> assumption
  · intros
    apply NamedEvconCost.selected <;> assumption
  · intros
    apply NamedEvconCost.skipped <;> assumption
  · intros
    apply NamedApplyCost.anonymous <;> assumption
  · intros
    apply NamedApplyCost.resolve <;> assumption
  · intros
    apply NamedApplyCost.eq <;> assumption
  · intros
    apply NamedApplyCost.cons <;> assumption
  · intros
    apply NamedApplyCost.atom <;> assumption
  · intros
    apply NamedApplyCost.car <;> assumption
  · intros
    apply NamedApplyCost.cdr <;> assumption
  · intros
    apply NamedApplyCost.read <;> assumption
  · intros
    apply NamedApplyCost.print <;> assumption

/-- Every certified source node exposes its own source final capacities. -/
theorem certified_evlis_resources {metadata : PrimitiveSourceMetadata} {ceiling : EvaluationCeiling}
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : CertifiedEvlisCost metadata ceiling st expression environment out result events cost before after) : SourceNodeResources ceiling out after := by
  cases source <;> assumption

/-- Certified source semantics still imply the EXACT original specification. -/
theorem certified_evlis_original {metadata : PrimitiveSourceMetadata} {ceiling : EvaluationCeiling}
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : CertifiedEvlisCost metadata ceiling st expression environment out result events cost before after) : AssemblyLisp.Evlis (originalPrimitiveEffects metadata) st expression environment out result events :=
  named_evlis_original (certified_evlis_cost_erases source)

/-- Erase source-only resources/representation/GC certificates to the EXACT
annotated source relation. This proves no source certificate existence/completeness. -/
theorem certified_evcon_cost_erases {metadata : PrimitiveSourceMetadata} {ceiling : EvaluationCeiling}
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : CertifiedEvconCost metadata ceiling st expression environment out result events cost before after) : NamedEvconCost metadata st expression environment out result events cost before after := by
  refine CertifiedEvconCost.rec
    (motive_1:=fun st expression environment out result events cost before after _=>NamedEvalCost metadata st expression environment out result events cost before after)
    (motive_2:=fun st expression environment out result events cost before after _=>NamedEvlisCost metadata st expression environment out result events cost before after)
    (motive_3:=fun st expression environment out result events cost before after _=>NamedEvconCost metadata st expression environment out result events cost before after)
    (motive_4:=fun st function arguments environment out result events cost before after _=>NamedApplyCost metadata st function arguments environment out result events cost before after)
    ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_ source
  · intros
    exact NamedEvalCost.nil _ _ _
  · intros
    apply NamedEvalCost.symbol <;> assumption
  · intros
    apply NamedEvalCost.quoted <;> assumption
  · intros
    apply NamedEvalCost.conditional <;> assumption
  · intros
    apply NamedEvalCost.application <;> assumption
  · intros
    exact NamedEvlisCost.nil _ _ _
  · intros
    apply NamedEvlisCost.cons <;> assumption
  · intros
    apply NamedEvconCost.selected <;> assumption
  · intros
    apply NamedEvconCost.skipped <;> assumption
  · intros
    apply NamedApplyCost.anonymous <;> assumption
  · intros
    apply NamedApplyCost.resolve <;> assumption
  · intros
    apply NamedApplyCost.eq <;> assumption
  · intros
    apply NamedApplyCost.cons <;> assumption
  · intros
    apply NamedApplyCost.atom <;> assumption
  · intros
    apply NamedApplyCost.car <;> assumption
  · intros
    apply NamedApplyCost.cdr <;> assumption
  · intros
    apply NamedApplyCost.read <;> assumption
  · intros
    apply NamedApplyCost.print <;> assumption

/-- Every certified source node exposes its own source final capacities. -/
theorem certified_evcon_resources {metadata : PrimitiveSourceMetadata} {ceiling : EvaluationCeiling}
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : CertifiedEvconCost metadata ceiling st expression environment out result events cost before after) : SourceNodeResources ceiling out after := by
  cases source <;> assumption

/-- Certified source semantics still imply the EXACT original specification. -/
theorem certified_evcon_original {metadata : PrimitiveSourceMetadata} {ceiling : EvaluationCeiling}
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : CertifiedEvconCost metadata ceiling st expression environment out result events cost before after) : AssemblyLisp.Evcon (originalPrimitiveEffects metadata) st expression environment out result events :=
  named_evcon_original (certified_evcon_cost_erases source)

/-- Erase source-only resources/representation/GC certificates to the EXACT
annotated source relation. This proves no source certificate existence/completeness. -/
theorem certified_apply_cost_erases {metadata : PrimitiveSourceMetadata} {ceiling : EvaluationCeiling}
    {st out : AssemblyLisp.EvalState} {function arguments environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : CertifiedApplyCost metadata ceiling st function arguments environment out result events cost before after) : NamedApplyCost metadata st function arguments environment out result events cost before after := by
  refine CertifiedApplyCost.rec
    (motive_1:=fun st expression environment out result events cost before after _=>NamedEvalCost metadata st expression environment out result events cost before after)
    (motive_2:=fun st expression environment out result events cost before after _=>NamedEvlisCost metadata st expression environment out result events cost before after)
    (motive_3:=fun st expression environment out result events cost before after _=>NamedEvconCost metadata st expression environment out result events cost before after)
    (motive_4:=fun st function arguments environment out result events cost before after _=>NamedApplyCost metadata st function arguments environment out result events cost before after)
    ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_ source
  · intros
    exact NamedEvalCost.nil _ _ _
  · intros
    apply NamedEvalCost.symbol <;> assumption
  · intros
    apply NamedEvalCost.quoted <;> assumption
  · intros
    apply NamedEvalCost.conditional <;> assumption
  · intros
    apply NamedEvalCost.application <;> assumption
  · intros
    exact NamedEvlisCost.nil _ _ _
  · intros
    apply NamedEvlisCost.cons <;> assumption
  · intros
    apply NamedEvconCost.selected <;> assumption
  · intros
    apply NamedEvconCost.skipped <;> assumption
  · intros
    apply NamedApplyCost.anonymous <;> assumption
  · intros
    apply NamedApplyCost.resolve <;> assumption
  · intros
    apply NamedApplyCost.eq <;> assumption
  · intros
    apply NamedApplyCost.cons <;> assumption
  · intros
    apply NamedApplyCost.atom <;> assumption
  · intros
    apply NamedApplyCost.car <;> assumption
  · intros
    apply NamedApplyCost.cdr <;> assumption
  · intros
    apply NamedApplyCost.read <;> assumption
  · intros
    apply NamedApplyCost.print <;> assumption

/-- Every certified source node exposes its own source final capacities. -/
theorem certified_apply_resources {metadata : PrimitiveSourceMetadata} {ceiling : EvaluationCeiling}
    {st out : AssemblyLisp.EvalState} {function arguments environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : CertifiedApplyCost metadata ceiling st function arguments environment out result events cost before after) : SourceNodeResources ceiling out after := by
  cases source <;> assumption

/-- Certified source semantics still imply the EXACT original specification. -/
theorem certified_apply_original {metadata : PrimitiveSourceMetadata} {ceiling : EvaluationCeiling}
    {st out : AssemblyLisp.EvalState} {function arguments environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : CertifiedApplyCost metadata ceiling st function arguments environment out result events cost before after) : AssemblyLisp.Apply (originalPrimitiveEffects metadata) st function arguments environment out result events :=
  named_apply_original (certified_apply_cost_erases source)

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.certified_eval_cost_erases
#print axioms SectorLisp.WasmBridge.certified_eval_resources
#print axioms SectorLisp.WasmBridge.certified_eval_original
#print axioms SectorLisp.WasmBridge.certified_evlis_cost_erases
#print axioms SectorLisp.WasmBridge.certified_evlis_resources
#print axioms SectorLisp.WasmBridge.certified_evlis_original
#print axioms SectorLisp.WasmBridge.certified_evcon_cost_erases
#print axioms SectorLisp.WasmBridge.certified_evcon_resources
#print axioms SectorLisp.WasmBridge.certified_evcon_original
#print axioms SectorLisp.WasmBridge.certified_apply_cost_erases
#print axioms SectorLisp.WasmBridge.certified_apply_resources
#print axioms SectorLisp.WasmBridge.certified_apply_original
