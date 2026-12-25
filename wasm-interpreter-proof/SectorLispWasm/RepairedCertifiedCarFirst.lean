import SectorLispWasm.RepairedEvalHeapInvariant
import SectorLispWasm.CertifiedSourceProperties

namespace SectorLisp.WasmBridge
open SlispCompiler.Wasm

/- The SAME certified source tree implies the executable car-first specification.
Its existing per-application GC compatibility is used directly. No equivalence
for arbitrary mixed-order collections or certificate completeness is asserted. -/
theorem certified_eval_car_first {metadata : PrimitiveSourceMetadata} {ceiling : EvaluationCeiling}
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : CertifiedEvalCost metadata ceiling st expression environment out result events cost before after) : AssemblyLisp.CarFirst.Eval (originalPrimitiveEffects metadata) st expression environment out result events := by
  refine CertifiedEvalCost.rec
    (motive_1:=fun st expression environment out result events cost before after _=>AssemblyLisp.CarFirst.Eval (originalPrimitiveEffects metadata) st expression environment out result events)
    (motive_2:=fun st expression environment out result events cost before after _=>AssemblyLisp.CarFirst.Evlis (originalPrimitiveEffects metadata) st expression environment out result events)
    (motive_3:=fun st expression environment out result events cost before after _=>AssemblyLisp.CarFirst.Evcon (originalPrimitiveEffects metadata) st expression environment out result events)
    (motive_4:=fun st function arguments environment out result events cost before after _=>AssemblyLisp.CarFirst.Apply (originalPrimitiveEffects metadata) st function arguments environment out result events)
    ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_ source
  · intros
    exact AssemblyLisp.CarFirst.Eval.nil _ _
  · intros
    apply AssemblyLisp.CarFirst.Eval.symbol
    · assumption
    · apply assoc_cost_erases; assumption
  · intros
    apply AssemblyLisp.CarFirst.Eval.quoted <;> assumption
  · intros
    apply AssemblyLisp.CarFirst.Eval.conditional <;> assumption
  · intros
    apply AssemblyLisp.CarFirst.Eval.application
    all_goals first | assumption | exact SourceGcCompatibility.collected ‹SourceGcCompatibility _ _ _ _ _ _ _›
  · intros
    exact AssemblyLisp.CarFirst.Evlis.nil _ _
  · intros
    apply AssemblyLisp.CarFirst.Evlis.cons <;> assumption
  · intros
    apply AssemblyLisp.CarFirst.Evcon.selected <;> assumption
  · intros
    apply AssemblyLisp.CarFirst.Evcon.skipped <;> assumption
  · intros
    apply AssemblyLisp.CarFirst.Apply.anonymous
    all_goals first | assumption | (apply pairlis_cost_erases; assumption)
  · intros
    apply AssemblyLisp.CarFirst.Apply.resolve
    all_goals first | assumption | (apply assoc_cost_erases; assumption)
  · intros
    apply AssemblyLisp.CarFirst.Apply.eq <;> assumption
  · intros
    apply AssemblyLisp.CarFirst.Apply.cons <;> assumption
  · intros
    apply AssemblyLisp.CarFirst.Apply.atom <;> assumption
  · intros
    apply AssemblyLisp.CarFirst.Apply.car <;> assumption
  · intros
    apply AssemblyLisp.CarFirst.Apply.cdr <;> assumption
  · intros
    apply AssemblyLisp.CarFirst.Apply.read
    all_goals first | assumption | exact (original_primitive_cost_spec metadata).readErase (named_read_cost_erases (by assumption))
  · intros
    apply AssemblyLisp.CarFirst.Apply.print
    all_goals first | assumption | exact (original_primitive_cost_spec metadata).printErase (named_print_cost_erases (by assumption))

theorem certified_evlis_car_first {metadata : PrimitiveSourceMetadata} {ceiling : EvaluationCeiling}
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : CertifiedEvlisCost metadata ceiling st expression environment out result events cost before after) : AssemblyLisp.CarFirst.Evlis (originalPrimitiveEffects metadata) st expression environment out result events := by
  refine CertifiedEvlisCost.rec
    (motive_1:=fun st expression environment out result events cost before after _=>AssemblyLisp.CarFirst.Eval (originalPrimitiveEffects metadata) st expression environment out result events)
    (motive_2:=fun st expression environment out result events cost before after _=>AssemblyLisp.CarFirst.Evlis (originalPrimitiveEffects metadata) st expression environment out result events)
    (motive_3:=fun st expression environment out result events cost before after _=>AssemblyLisp.CarFirst.Evcon (originalPrimitiveEffects metadata) st expression environment out result events)
    (motive_4:=fun st function arguments environment out result events cost before after _=>AssemblyLisp.CarFirst.Apply (originalPrimitiveEffects metadata) st function arguments environment out result events)
    ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_ source
  · intros
    exact AssemblyLisp.CarFirst.Eval.nil _ _
  · intros
    apply AssemblyLisp.CarFirst.Eval.symbol
    · assumption
    · apply assoc_cost_erases; assumption
  · intros
    apply AssemblyLisp.CarFirst.Eval.quoted <;> assumption
  · intros
    apply AssemblyLisp.CarFirst.Eval.conditional <;> assumption
  · intros
    apply AssemblyLisp.CarFirst.Eval.application
    all_goals first | assumption | exact SourceGcCompatibility.collected ‹SourceGcCompatibility _ _ _ _ _ _ _›
  · intros
    exact AssemblyLisp.CarFirst.Evlis.nil _ _
  · intros
    apply AssemblyLisp.CarFirst.Evlis.cons <;> assumption
  · intros
    apply AssemblyLisp.CarFirst.Evcon.selected <;> assumption
  · intros
    apply AssemblyLisp.CarFirst.Evcon.skipped <;> assumption
  · intros
    apply AssemblyLisp.CarFirst.Apply.anonymous
    all_goals first | assumption | (apply pairlis_cost_erases; assumption)
  · intros
    apply AssemblyLisp.CarFirst.Apply.resolve
    all_goals first | assumption | (apply assoc_cost_erases; assumption)
  · intros
    apply AssemblyLisp.CarFirst.Apply.eq <;> assumption
  · intros
    apply AssemblyLisp.CarFirst.Apply.cons <;> assumption
  · intros
    apply AssemblyLisp.CarFirst.Apply.atom <;> assumption
  · intros
    apply AssemblyLisp.CarFirst.Apply.car <;> assumption
  · intros
    apply AssemblyLisp.CarFirst.Apply.cdr <;> assumption
  · intros
    apply AssemblyLisp.CarFirst.Apply.read
    all_goals first | assumption | exact (original_primitive_cost_spec metadata).readErase (named_read_cost_erases (by assumption))
  · intros
    apply AssemblyLisp.CarFirst.Apply.print
    all_goals first | assumption | exact (original_primitive_cost_spec metadata).printErase (named_print_cost_erases (by assumption))

theorem certified_evcon_car_first {metadata : PrimitiveSourceMetadata} {ceiling : EvaluationCeiling}
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : CertifiedEvconCost metadata ceiling st expression environment out result events cost before after) : AssemblyLisp.CarFirst.Evcon (originalPrimitiveEffects metadata) st expression environment out result events := by
  refine CertifiedEvconCost.rec
    (motive_1:=fun st expression environment out result events cost before after _=>AssemblyLisp.CarFirst.Eval (originalPrimitiveEffects metadata) st expression environment out result events)
    (motive_2:=fun st expression environment out result events cost before after _=>AssemblyLisp.CarFirst.Evlis (originalPrimitiveEffects metadata) st expression environment out result events)
    (motive_3:=fun st expression environment out result events cost before after _=>AssemblyLisp.CarFirst.Evcon (originalPrimitiveEffects metadata) st expression environment out result events)
    (motive_4:=fun st function arguments environment out result events cost before after _=>AssemblyLisp.CarFirst.Apply (originalPrimitiveEffects metadata) st function arguments environment out result events)
    ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_ source
  · intros
    exact AssemblyLisp.CarFirst.Eval.nil _ _
  · intros
    apply AssemblyLisp.CarFirst.Eval.symbol
    · assumption
    · apply assoc_cost_erases; assumption
  · intros
    apply AssemblyLisp.CarFirst.Eval.quoted <;> assumption
  · intros
    apply AssemblyLisp.CarFirst.Eval.conditional <;> assumption
  · intros
    apply AssemblyLisp.CarFirst.Eval.application
    all_goals first | assumption | exact SourceGcCompatibility.collected ‹SourceGcCompatibility _ _ _ _ _ _ _›
  · intros
    exact AssemblyLisp.CarFirst.Evlis.nil _ _
  · intros
    apply AssemblyLisp.CarFirst.Evlis.cons <;> assumption
  · intros
    apply AssemblyLisp.CarFirst.Evcon.selected <;> assumption
  · intros
    apply AssemblyLisp.CarFirst.Evcon.skipped <;> assumption
  · intros
    apply AssemblyLisp.CarFirst.Apply.anonymous
    all_goals first | assumption | (apply pairlis_cost_erases; assumption)
  · intros
    apply AssemblyLisp.CarFirst.Apply.resolve
    all_goals first | assumption | (apply assoc_cost_erases; assumption)
  · intros
    apply AssemblyLisp.CarFirst.Apply.eq <;> assumption
  · intros
    apply AssemblyLisp.CarFirst.Apply.cons <;> assumption
  · intros
    apply AssemblyLisp.CarFirst.Apply.atom <;> assumption
  · intros
    apply AssemblyLisp.CarFirst.Apply.car <;> assumption
  · intros
    apply AssemblyLisp.CarFirst.Apply.cdr <;> assumption
  · intros
    apply AssemblyLisp.CarFirst.Apply.read
    all_goals first | assumption | exact (original_primitive_cost_spec metadata).readErase (named_read_cost_erases (by assumption))
  · intros
    apply AssemblyLisp.CarFirst.Apply.print
    all_goals first | assumption | exact (original_primitive_cost_spec metadata).printErase (named_print_cost_erases (by assumption))

theorem certified_apply_car_first {metadata : PrimitiveSourceMetadata} {ceiling : EvaluationCeiling}
    {st out : AssemblyLisp.EvalState} {function arguments environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : CertifiedApplyCost metadata ceiling st function arguments environment out result events cost before after) : AssemblyLisp.CarFirst.Apply (originalPrimitiveEffects metadata) st function arguments environment out result events := by
  refine CertifiedApplyCost.rec
    (motive_1:=fun st expression environment out result events cost before after _=>AssemblyLisp.CarFirst.Eval (originalPrimitiveEffects metadata) st expression environment out result events)
    (motive_2:=fun st expression environment out result events cost before after _=>AssemblyLisp.CarFirst.Evlis (originalPrimitiveEffects metadata) st expression environment out result events)
    (motive_3:=fun st expression environment out result events cost before after _=>AssemblyLisp.CarFirst.Evcon (originalPrimitiveEffects metadata) st expression environment out result events)
    (motive_4:=fun st function arguments environment out result events cost before after _=>AssemblyLisp.CarFirst.Apply (originalPrimitiveEffects metadata) st function arguments environment out result events)
    ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_ source
  · intros
    exact AssemblyLisp.CarFirst.Eval.nil _ _
  · intros
    apply AssemblyLisp.CarFirst.Eval.symbol
    · assumption
    · apply assoc_cost_erases; assumption
  · intros
    apply AssemblyLisp.CarFirst.Eval.quoted <;> assumption
  · intros
    apply AssemblyLisp.CarFirst.Eval.conditional <;> assumption
  · intros
    apply AssemblyLisp.CarFirst.Eval.application
    all_goals first | assumption | exact SourceGcCompatibility.collected ‹SourceGcCompatibility _ _ _ _ _ _ _›
  · intros
    exact AssemblyLisp.CarFirst.Evlis.nil _ _
  · intros
    apply AssemblyLisp.CarFirst.Evlis.cons <;> assumption
  · intros
    apply AssemblyLisp.CarFirst.Evcon.selected <;> assumption
  · intros
    apply AssemblyLisp.CarFirst.Evcon.skipped <;> assumption
  · intros
    apply AssemblyLisp.CarFirst.Apply.anonymous
    all_goals first | assumption | (apply pairlis_cost_erases; assumption)
  · intros
    apply AssemblyLisp.CarFirst.Apply.resolve
    all_goals first | assumption | (apply assoc_cost_erases; assumption)
  · intros
    apply AssemblyLisp.CarFirst.Apply.eq <;> assumption
  · intros
    apply AssemblyLisp.CarFirst.Apply.cons <;> assumption
  · intros
    apply AssemblyLisp.CarFirst.Apply.atom <;> assumption
  · intros
    apply AssemblyLisp.CarFirst.Apply.car <;> assumption
  · intros
    apply AssemblyLisp.CarFirst.Apply.cdr <;> assumption
  · intros
    apply AssemblyLisp.CarFirst.Apply.read
    all_goals first | assumption | exact (original_primitive_cost_spec metadata).readErase (named_read_cost_erases (by assumption))
  · intros
    apply AssemblyLisp.CarFirst.Apply.print
    all_goals first | assumption | exact (original_primitive_cost_spec metadata).printErase (named_print_cost_erases (by assumption))

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.certified_eval_car_first
#print axioms SectorLisp.WasmBridge.certified_evlis_car_first
#print axioms SectorLisp.WasmBridge.certified_evcon_car_first
#print axioms SectorLisp.WasmBridge.certified_apply_car_first
