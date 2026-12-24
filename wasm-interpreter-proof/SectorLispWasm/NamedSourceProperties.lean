import SectorLispWasm.NamedSourceCost

namespace SectorLisp.WasmBridge

/-- Erase SOURCE boundary annotations through ALL18 constructors, preserving
EXACT states, results, tick costs, ordered events and BOTH original GC choices. -/
theorem named_eval_cost_erases {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : NamedEvalCost metadata st expression environment out result events cost before after) :
    EvalCost (originalPrimitiveEffects metadata) (originalPrimitiveCosts metadata) st expression environment out result events cost := by
  refine NamedEvalCost.rec
    (motive_1:=fun st expression environment out result events cost before after _=>EvalCost (originalPrimitiveEffects metadata) (originalPrimitiveCosts metadata) st expression environment out result events cost)
    (motive_2:=fun st expression environment out result events cost before after _=>EvlisCost (originalPrimitiveEffects metadata) (originalPrimitiveCosts metadata) st expression environment out result events cost)
    (motive_3:=fun st expression environment out result events cost before after _=>EvconCost (originalPrimitiveEffects metadata) (originalPrimitiveCosts metadata) st expression environment out result events cost)
    (motive_4:=fun st function arguments environment out result events cost before after _=>ApplyCost (originalPrimitiveEffects metadata) (originalPrimitiveCosts metadata) st function arguments environment out result events cost)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  · intros
    exact EvalCost.nil _ _
  · intros
    apply EvalCost.symbol <;> assumption
  · intros
    apply EvalCost.quoted <;> assumption
  · intros
    apply EvalCost.conditional <;> assumption
  · intros
    apply EvalCost.application <;> assumption
  · intros
    exact EvlisCost.nil _ _
  · intros
    apply EvlisCost.cons <;> assumption
  · intros
    apply EvconCost.selected <;> assumption
  · intros
    apply EvconCost.skipped <;> assumption
  · intros
    apply ApplyCost.anonymous <;> assumption
  · intros
    apply ApplyCost.resolve <;> assumption
  · intros
    apply ApplyCost.eq <;> assumption
  · intros
    apply ApplyCost.cons <;> assumption
  · intros
    apply ApplyCost.atom <;> assumption
  · intros
    apply ApplyCost.car <;> assumption
  · intros
    apply ApplyCost.cdr <;> assumption
  · intros
    apply ApplyCost.read
    · assumption
    · assumption
    · exact named_read_cost_erases (by assumption)
  · intros
    apply ApplyCost.print
    · assumption
    · assumption
    · exact named_print_cost_erases (by assumption)

/-- Erase SOURCE boundary annotations through ALL18 constructors, preserving
EXACT states, results, tick costs, ordered events and BOTH original GC choices. -/
theorem named_evlis_cost_erases {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : NamedEvlisCost metadata st expression environment out result events cost before after) :
    EvlisCost (originalPrimitiveEffects metadata) (originalPrimitiveCosts metadata) st expression environment out result events cost := by
  refine NamedEvlisCost.rec
    (motive_1:=fun st expression environment out result events cost before after _=>EvalCost (originalPrimitiveEffects metadata) (originalPrimitiveCosts metadata) st expression environment out result events cost)
    (motive_2:=fun st expression environment out result events cost before after _=>EvlisCost (originalPrimitiveEffects metadata) (originalPrimitiveCosts metadata) st expression environment out result events cost)
    (motive_3:=fun st expression environment out result events cost before after _=>EvconCost (originalPrimitiveEffects metadata) (originalPrimitiveCosts metadata) st expression environment out result events cost)
    (motive_4:=fun st function arguments environment out result events cost before after _=>ApplyCost (originalPrimitiveEffects metadata) (originalPrimitiveCosts metadata) st function arguments environment out result events cost)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  · intros
    exact EvalCost.nil _ _
  · intros
    apply EvalCost.symbol <;> assumption
  · intros
    apply EvalCost.quoted <;> assumption
  · intros
    apply EvalCost.conditional <;> assumption
  · intros
    apply EvalCost.application <;> assumption
  · intros
    exact EvlisCost.nil _ _
  · intros
    apply EvlisCost.cons <;> assumption
  · intros
    apply EvconCost.selected <;> assumption
  · intros
    apply EvconCost.skipped <;> assumption
  · intros
    apply ApplyCost.anonymous <;> assumption
  · intros
    apply ApplyCost.resolve <;> assumption
  · intros
    apply ApplyCost.eq <;> assumption
  · intros
    apply ApplyCost.cons <;> assumption
  · intros
    apply ApplyCost.atom <;> assumption
  · intros
    apply ApplyCost.car <;> assumption
  · intros
    apply ApplyCost.cdr <;> assumption
  · intros
    apply ApplyCost.read
    · assumption
    · assumption
    · exact named_read_cost_erases (by assumption)
  · intros
    apply ApplyCost.print
    · assumption
    · assumption
    · exact named_print_cost_erases (by assumption)

/-- Erase SOURCE boundary annotations through ALL18 constructors, preserving
EXACT states, results, tick costs, ordered events and BOTH original GC choices. -/
theorem named_evcon_cost_erases {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : NamedEvconCost metadata st expression environment out result events cost before after) :
    EvconCost (originalPrimitiveEffects metadata) (originalPrimitiveCosts metadata) st expression environment out result events cost := by
  refine NamedEvconCost.rec
    (motive_1:=fun st expression environment out result events cost before after _=>EvalCost (originalPrimitiveEffects metadata) (originalPrimitiveCosts metadata) st expression environment out result events cost)
    (motive_2:=fun st expression environment out result events cost before after _=>EvlisCost (originalPrimitiveEffects metadata) (originalPrimitiveCosts metadata) st expression environment out result events cost)
    (motive_3:=fun st expression environment out result events cost before after _=>EvconCost (originalPrimitiveEffects metadata) (originalPrimitiveCosts metadata) st expression environment out result events cost)
    (motive_4:=fun st function arguments environment out result events cost before after _=>ApplyCost (originalPrimitiveEffects metadata) (originalPrimitiveCosts metadata) st function arguments environment out result events cost)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  · intros
    exact EvalCost.nil _ _
  · intros
    apply EvalCost.symbol <;> assumption
  · intros
    apply EvalCost.quoted <;> assumption
  · intros
    apply EvalCost.conditional <;> assumption
  · intros
    apply EvalCost.application <;> assumption
  · intros
    exact EvlisCost.nil _ _
  · intros
    apply EvlisCost.cons <;> assumption
  · intros
    apply EvconCost.selected <;> assumption
  · intros
    apply EvconCost.skipped <;> assumption
  · intros
    apply ApplyCost.anonymous <;> assumption
  · intros
    apply ApplyCost.resolve <;> assumption
  · intros
    apply ApplyCost.eq <;> assumption
  · intros
    apply ApplyCost.cons <;> assumption
  · intros
    apply ApplyCost.atom <;> assumption
  · intros
    apply ApplyCost.car <;> assumption
  · intros
    apply ApplyCost.cdr <;> assumption
  · intros
    apply ApplyCost.read
    · assumption
    · assumption
    · exact named_read_cost_erases (by assumption)
  · intros
    apply ApplyCost.print
    · assumption
    · assumption
    · exact named_print_cost_erases (by assumption)

/-- Erase SOURCE boundary annotations through ALL18 constructors, preserving
EXACT states, results, tick costs, ordered events and BOTH original GC choices. -/
theorem named_apply_cost_erases {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {function arguments environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : NamedApplyCost metadata st function arguments environment out result events cost before after) :
    ApplyCost (originalPrimitiveEffects metadata) (originalPrimitiveCosts metadata) st function arguments environment out result events cost := by
  refine NamedApplyCost.rec
    (motive_1:=fun st expression environment out result events cost before after _=>EvalCost (originalPrimitiveEffects metadata) (originalPrimitiveCosts metadata) st expression environment out result events cost)
    (motive_2:=fun st expression environment out result events cost before after _=>EvlisCost (originalPrimitiveEffects metadata) (originalPrimitiveCosts metadata) st expression environment out result events cost)
    (motive_3:=fun st expression environment out result events cost before after _=>EvconCost (originalPrimitiveEffects metadata) (originalPrimitiveCosts metadata) st expression environment out result events cost)
    (motive_4:=fun st function arguments environment out result events cost before after _=>ApplyCost (originalPrimitiveEffects metadata) (originalPrimitiveCosts metadata) st function arguments environment out result events cost)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  · intros
    exact EvalCost.nil _ _
  · intros
    apply EvalCost.symbol <;> assumption
  · intros
    apply EvalCost.quoted <;> assumption
  · intros
    apply EvalCost.conditional <;> assumption
  · intros
    apply EvalCost.application <;> assumption
  · intros
    exact EvlisCost.nil _ _
  · intros
    apply EvlisCost.cons <;> assumption
  · intros
    apply EvconCost.selected <;> assumption
  · intros
    apply EvconCost.skipped <;> assumption
  · intros
    apply ApplyCost.anonymous <;> assumption
  · intros
    apply ApplyCost.resolve <;> assumption
  · intros
    apply ApplyCost.eq <;> assumption
  · intros
    apply ApplyCost.cons <;> assumption
  · intros
    apply ApplyCost.atom <;> assumption
  · intros
    apply ApplyCost.car <;> assumption
  · intros
    apply ApplyCost.cdr <;> assumption
  · intros
    apply ApplyCost.read
    · assumption
    · assumption
    · exact named_read_cost_erases (by assumption)
  · intros
    apply ApplyCost.print
    · assumption
    · assumption
    · exact named_print_cost_erases (by assumption)

/-- Every annotated SOURCE node only appends names and advances the frontier.
ALL child boundaries compose in execution order, including ordinary GC application. -/
theorem named_eval_cost_extension {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : NamedEvalCost metadata st expression environment out result events cost before after) :
    SourceNamesExtension before after := by
  refine NamedEvalCost.rec
    (motive_1:=fun st expression environment out result events cost before after _=>SourceNamesExtension before after)
    (motive_2:=fun st expression environment out result events cost before after _=>SourceNamesExtension before after)
    (motive_3:=fun st expression environment out result events cost before after _=>SourceNamesExtension before after)
    (motive_4:=fun st function arguments environment out result events cost before after _=>SourceNamesExtension before after)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  · intros
    exact SourceNamesExtension.refl _
  · intros
    exact SourceNamesExtension.refl _
  · intros
    exact SourceNamesExtension.refl _
  · intros
    assumption
  · intros
    apply SourceNamesExtension.trans <;> assumption
  · intros
    exact SourceNamesExtension.refl _
  · intros
    apply SourceNamesExtension.trans <;> assumption
  · intros
    apply SourceNamesExtension.trans <;> assumption
  · intros
    apply SourceNamesExtension.trans <;> assumption
  · intros
    assumption
  · intros
    assumption
  · intros
    exact SourceNamesExtension.refl _
  · intros
    exact SourceNamesExtension.refl _
  · intros
    exact SourceNamesExtension.refl _
  · intros
    exact SourceNamesExtension.refl _
  · intros
    exact SourceNamesExtension.refl _
  · intros
    exact named_read_cost_extension (by assumption)
  · intros
    exact named_print_cost_extension (by assumption)

/-- Every annotated SOURCE node only appends names and advances the frontier.
ALL child boundaries compose in execution order, including ordinary GC application. -/
theorem named_evlis_cost_extension {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : NamedEvlisCost metadata st expression environment out result events cost before after) :
    SourceNamesExtension before after := by
  refine NamedEvlisCost.rec
    (motive_1:=fun st expression environment out result events cost before after _=>SourceNamesExtension before after)
    (motive_2:=fun st expression environment out result events cost before after _=>SourceNamesExtension before after)
    (motive_3:=fun st expression environment out result events cost before after _=>SourceNamesExtension before after)
    (motive_4:=fun st function arguments environment out result events cost before after _=>SourceNamesExtension before after)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  · intros
    exact SourceNamesExtension.refl _
  · intros
    exact SourceNamesExtension.refl _
  · intros
    exact SourceNamesExtension.refl _
  · intros
    assumption
  · intros
    apply SourceNamesExtension.trans <;> assumption
  · intros
    exact SourceNamesExtension.refl _
  · intros
    apply SourceNamesExtension.trans <;> assumption
  · intros
    apply SourceNamesExtension.trans <;> assumption
  · intros
    apply SourceNamesExtension.trans <;> assumption
  · intros
    assumption
  · intros
    assumption
  · intros
    exact SourceNamesExtension.refl _
  · intros
    exact SourceNamesExtension.refl _
  · intros
    exact SourceNamesExtension.refl _
  · intros
    exact SourceNamesExtension.refl _
  · intros
    exact SourceNamesExtension.refl _
  · intros
    exact named_read_cost_extension (by assumption)
  · intros
    exact named_print_cost_extension (by assumption)

/-- Every annotated SOURCE node only appends names and advances the frontier.
ALL child boundaries compose in execution order, including ordinary GC application. -/
theorem named_evcon_cost_extension {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : NamedEvconCost metadata st expression environment out result events cost before after) :
    SourceNamesExtension before after := by
  refine NamedEvconCost.rec
    (motive_1:=fun st expression environment out result events cost before after _=>SourceNamesExtension before after)
    (motive_2:=fun st expression environment out result events cost before after _=>SourceNamesExtension before after)
    (motive_3:=fun st expression environment out result events cost before after _=>SourceNamesExtension before after)
    (motive_4:=fun st function arguments environment out result events cost before after _=>SourceNamesExtension before after)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  · intros
    exact SourceNamesExtension.refl _
  · intros
    exact SourceNamesExtension.refl _
  · intros
    exact SourceNamesExtension.refl _
  · intros
    assumption
  · intros
    apply SourceNamesExtension.trans <;> assumption
  · intros
    exact SourceNamesExtension.refl _
  · intros
    apply SourceNamesExtension.trans <;> assumption
  · intros
    apply SourceNamesExtension.trans <;> assumption
  · intros
    apply SourceNamesExtension.trans <;> assumption
  · intros
    assumption
  · intros
    assumption
  · intros
    exact SourceNamesExtension.refl _
  · intros
    exact SourceNamesExtension.refl _
  · intros
    exact SourceNamesExtension.refl _
  · intros
    exact SourceNamesExtension.refl _
  · intros
    exact SourceNamesExtension.refl _
  · intros
    exact named_read_cost_extension (by assumption)
  · intros
    exact named_print_cost_extension (by assumption)

/-- Every annotated SOURCE node only appends names and advances the frontier.
ALL child boundaries compose in execution order, including ordinary GC application. -/
theorem named_apply_cost_extension {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {function arguments environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : NamedApplyCost metadata st function arguments environment out result events cost before after) :
    SourceNamesExtension before after := by
  refine NamedApplyCost.rec
    (motive_1:=fun st expression environment out result events cost before after _=>SourceNamesExtension before after)
    (motive_2:=fun st expression environment out result events cost before after _=>SourceNamesExtension before after)
    (motive_3:=fun st expression environment out result events cost before after _=>SourceNamesExtension before after)
    (motive_4:=fun st function arguments environment out result events cost before after _=>SourceNamesExtension before after)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  · intros
    exact SourceNamesExtension.refl _
  · intros
    exact SourceNamesExtension.refl _
  · intros
    exact SourceNamesExtension.refl _
  · intros
    assumption
  · intros
    apply SourceNamesExtension.trans <;> assumption
  · intros
    exact SourceNamesExtension.refl _
  · intros
    apply SourceNamesExtension.trans <;> assumption
  · intros
    apply SourceNamesExtension.trans <;> assumption
  · intros
    apply SourceNamesExtension.trans <;> assumption
  · intros
    assumption
  · intros
    assumption
  · intros
    exact SourceNamesExtension.refl _
  · intros
    exact SourceNamesExtension.refl _
  · intros
    exact SourceNamesExtension.refl _
  · intros
    exact SourceNamesExtension.refl _
  · intros
    exact SourceNamesExtension.refl _
  · intros
    exact named_read_cost_extension (by assumption)
  · intros
    exact named_print_cost_extension (by assumption)

/-- The annotated relation proves the ORIGINAL Sector Lisp relation, without
changing its results/events/GC order. This is erasure, NOT annotation completeness. -/
theorem named_eval_original {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : NamedEvalCost metadata st expression environment out result events cost before after) : AssemblyLisp.Eval (originalPrimitiveEffects metadata) st expression environment out result events :=
  eval_cost_erases (original_primitive_cost_spec metadata) (named_eval_cost_erases source)

/-- Every spelling visible before this SOURCE node survives all its child calls. -/
theorem named_eval_preserves_spelling {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : NamedEvalCost metadata st expression environment out result events cost before after) {offset : Nat} {name : List X86.Byte} (found : before.spelling offset=some name) :
    after.spelling offset=some name := (named_eval_cost_extension source).spelling found

/-- Ordered original source I/O and exact input consumption are retained by erasure. -/
theorem named_eval_source_trace {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : NamedEvalCost metadata st expression environment out result events cost before after) : SourceTraceEffects st out events :=
  eval_source_trace (original_primitive_source_effects metadata) (named_eval_original source)

/-- The annotated relation proves the ORIGINAL Sector Lisp relation, without
changing its results/events/GC order. This is erasure, NOT annotation completeness. -/
theorem named_evlis_original {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : NamedEvlisCost metadata st expression environment out result events cost before after) : AssemblyLisp.Evlis (originalPrimitiveEffects metadata) st expression environment out result events :=
  evlis_cost_erases (original_primitive_cost_spec metadata) (named_evlis_cost_erases source)

/-- Every spelling visible before this SOURCE node survives all its child calls. -/
theorem named_evlis_preserves_spelling {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : NamedEvlisCost metadata st expression environment out result events cost before after) {offset : Nat} {name : List X86.Byte} (found : before.spelling offset=some name) :
    after.spelling offset=some name := (named_evlis_cost_extension source).spelling found

/-- Ordered original source I/O and exact input consumption are retained by erasure. -/
theorem named_evlis_source_trace {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : NamedEvlisCost metadata st expression environment out result events cost before after) : SourceTraceEffects st out events :=
  evlis_source_trace (original_primitive_source_effects metadata) (named_evlis_original source)

/-- The annotated relation proves the ORIGINAL Sector Lisp relation, without
changing its results/events/GC order. This is erasure, NOT annotation completeness. -/
theorem named_evcon_original {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : NamedEvconCost metadata st expression environment out result events cost before after) : AssemblyLisp.Evcon (originalPrimitiveEffects metadata) st expression environment out result events :=
  evcon_cost_erases (original_primitive_cost_spec metadata) (named_evcon_cost_erases source)

/-- Every spelling visible before this SOURCE node survives all its child calls. -/
theorem named_evcon_preserves_spelling {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : NamedEvconCost metadata st expression environment out result events cost before after) {offset : Nat} {name : List X86.Byte} (found : before.spelling offset=some name) :
    after.spelling offset=some name := (named_evcon_cost_extension source).spelling found

/-- Ordered original source I/O and exact input consumption are retained by erasure. -/
theorem named_evcon_source_trace {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : NamedEvconCost metadata st expression environment out result events cost before after) : SourceTraceEffects st out events :=
  evcon_source_trace (original_primitive_source_effects metadata) (named_evcon_original source)

/-- The annotated relation proves the ORIGINAL Sector Lisp relation, without
changing its results/events/GC order. This is erasure, NOT annotation completeness. -/
theorem named_apply_original {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {function arguments environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : NamedApplyCost metadata st function arguments environment out result events cost before after) : AssemblyLisp.Apply (originalPrimitiveEffects metadata) st function arguments environment out result events :=
  apply_cost_erases (original_primitive_cost_spec metadata) (named_apply_cost_erases source)

/-- Every spelling visible before this SOURCE node survives all its child calls. -/
theorem named_apply_preserves_spelling {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {function arguments environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : NamedApplyCost metadata st function arguments environment out result events cost before after) {offset : Nat} {name : List X86.Byte} (found : before.spelling offset=some name) :
    after.spelling offset=some name := (named_apply_cost_extension source).spelling found

/-- Ordered original source I/O and exact input consumption are retained by erasure. -/
theorem named_apply_source_trace {metadata : PrimitiveSourceMetadata}
    {st out : AssemblyLisp.EvalState} {function arguments environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : NamedApplyCost metadata st function arguments environment out result events cost before after) : SourceTraceEffects st out events :=
  apply_source_trace (original_primitive_source_effects metadata) (named_apply_original source)

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.named_eval_cost_erases
#print axioms SectorLisp.WasmBridge.named_eval_cost_extension
#print axioms SectorLisp.WasmBridge.named_eval_original
#print axioms SectorLisp.WasmBridge.named_eval_preserves_spelling
#print axioms SectorLisp.WasmBridge.named_eval_source_trace
#print axioms SectorLisp.WasmBridge.named_evlis_cost_erases
#print axioms SectorLisp.WasmBridge.named_evlis_cost_extension
#print axioms SectorLisp.WasmBridge.named_evlis_original
#print axioms SectorLisp.WasmBridge.named_evlis_preserves_spelling
#print axioms SectorLisp.WasmBridge.named_evlis_source_trace
#print axioms SectorLisp.WasmBridge.named_evcon_cost_erases
#print axioms SectorLisp.WasmBridge.named_evcon_cost_extension
#print axioms SectorLisp.WasmBridge.named_evcon_original
#print axioms SectorLisp.WasmBridge.named_evcon_preserves_spelling
#print axioms SectorLisp.WasmBridge.named_evcon_source_trace
#print axioms SectorLisp.WasmBridge.named_apply_cost_erases
#print axioms SectorLisp.WasmBridge.named_apply_cost_extension
#print axioms SectorLisp.WasmBridge.named_apply_original
#print axioms SectorLisp.WasmBridge.named_apply_preserves_spelling
#print axioms SectorLisp.WasmBridge.named_apply_source_trace
