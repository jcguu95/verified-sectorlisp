import SectorLispWasm.EvaluationCost

namespace SectorLisp.WasmBridge

/-- Shared cost induction erases to the EXACT original Eval, including all states,
results, collector order and ordered events. Only primitive source-interface soundness is used. -/
theorem eval_cost_erases {effects : AssemblyLisp.PrimitiveEffects} {primitive : PrimitiveCostRelations}
    (spec : PrimitiveCostSpec effects primitive) {st out : AssemblyLisp.EvalState}
    {expression environment result : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    (source : EvalCost effects primitive st expression environment out result events cost) :
    AssemblyLisp.Eval effects st expression environment out result events := by
  refine EvalCost.rec
    (motive_1:=fun st expression environment out result events _ _=>AssemblyLisp.Eval effects st expression environment out result events)
    (motive_2:=fun st expression environment out result events _ _=>AssemblyLisp.Evlis effects st expression environment out result events)
    (motive_3:=fun st expression environment out result events _ _=>AssemblyLisp.Evcon effects st expression environment out result events)
    (motive_4:=fun st function arguments environment out result events _ _=>AssemblyLisp.Apply effects st function arguments environment out result events)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  · intros
    exact AssemblyLisp.Eval.nil _ _
  · intros
    apply AssemblyLisp.Eval.symbol
    · assumption
    · exact assoc_cost_erases (by assumption)
  · intros
    apply AssemblyLisp.Eval.quoted
    · assumption
    · assumption
  · intros
    apply AssemblyLisp.Eval.conditional
    · assumption
    · assumption
  · intros
    apply AssemblyLisp.Eval.application
    · assumption
    · assumption
    · assumption
    · assumption
    · assumption
    · exact heap_collect_cost_erases (by assumption)
  · intros
    exact AssemblyLisp.Evlis.nil _ _
  · intros
    apply AssemblyLisp.Evlis.cons
    · assumption
    · assumption
    · assumption
    · assumption
  · intros
    apply AssemblyLisp.Evcon.selected
    · assumption
    · assumption
    · assumption
    · assumption
    · assumption
    · assumption
    · assumption
    · assumption
  · intros
    apply AssemblyLisp.Evcon.skipped
    · assumption
    · assumption
    · assumption
    · assumption
    · assumption
  · intros
    apply AssemblyLisp.Apply.anonymous
    · assumption
    · assumption
    · exact pairlis_cost_erases (by assumption)
    · assumption
    · assumption
    · assumption
  · intros
    apply AssemblyLisp.Apply.resolve
    · assumption
    · exact assoc_cost_erases (by assumption)
    · assumption
  · intros
    apply AssemblyLisp.Apply.eq
    · assumption
    · assumption
    · assumption
  · intros
    apply AssemblyLisp.Apply.cons
    · assumption
    · assumption
    · assumption
  · intros
    apply AssemblyLisp.Apply.atom
    · assumption
    · assumption
  · intros
    apply AssemblyLisp.Apply.car
    · assumption
    · assumption
    · assumption
  · intros
    apply AssemblyLisp.Apply.cdr
    · assumption
    · assumption
    · assumption
  · intros
    apply AssemblyLisp.Apply.read
    · assumption
    · assumption
    · exact spec.readErase (by assumption)
  · intros
    apply AssemblyLisp.Apply.print
    · assumption
    · assumption
    · exact spec.printErase (by assumption)

/-- Shared cost induction erases to the EXACT original Evlis, including all states,
results, collector order and ordered events. Only primitive source-interface soundness is used. -/
theorem evlis_cost_erases {effects : AssemblyLisp.PrimitiveEffects} {primitive : PrimitiveCostRelations}
    (spec : PrimitiveCostSpec effects primitive) {st out : AssemblyLisp.EvalState}
    {expression environment result : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    (source : EvlisCost effects primitive st expression environment out result events cost) :
    AssemblyLisp.Evlis effects st expression environment out result events := by
  refine EvlisCost.rec
    (motive_1:=fun st expression environment out result events _ _=>AssemblyLisp.Eval effects st expression environment out result events)
    (motive_2:=fun st expression environment out result events _ _=>AssemblyLisp.Evlis effects st expression environment out result events)
    (motive_3:=fun st expression environment out result events _ _=>AssemblyLisp.Evcon effects st expression environment out result events)
    (motive_4:=fun st function arguments environment out result events _ _=>AssemblyLisp.Apply effects st function arguments environment out result events)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  · intros
    exact AssemblyLisp.Eval.nil _ _
  · intros
    apply AssemblyLisp.Eval.symbol
    · assumption
    · exact assoc_cost_erases (by assumption)
  · intros
    apply AssemblyLisp.Eval.quoted
    · assumption
    · assumption
  · intros
    apply AssemblyLisp.Eval.conditional
    · assumption
    · assumption
  · intros
    apply AssemblyLisp.Eval.application
    · assumption
    · assumption
    · assumption
    · assumption
    · assumption
    · exact heap_collect_cost_erases (by assumption)
  · intros
    exact AssemblyLisp.Evlis.nil _ _
  · intros
    apply AssemblyLisp.Evlis.cons
    · assumption
    · assumption
    · assumption
    · assumption
  · intros
    apply AssemblyLisp.Evcon.selected
    · assumption
    · assumption
    · assumption
    · assumption
    · assumption
    · assumption
    · assumption
    · assumption
  · intros
    apply AssemblyLisp.Evcon.skipped
    · assumption
    · assumption
    · assumption
    · assumption
    · assumption
  · intros
    apply AssemblyLisp.Apply.anonymous
    · assumption
    · assumption
    · exact pairlis_cost_erases (by assumption)
    · assumption
    · assumption
    · assumption
  · intros
    apply AssemblyLisp.Apply.resolve
    · assumption
    · exact assoc_cost_erases (by assumption)
    · assumption
  · intros
    apply AssemblyLisp.Apply.eq
    · assumption
    · assumption
    · assumption
  · intros
    apply AssemblyLisp.Apply.cons
    · assumption
    · assumption
    · assumption
  · intros
    apply AssemblyLisp.Apply.atom
    · assumption
    · assumption
  · intros
    apply AssemblyLisp.Apply.car
    · assumption
    · assumption
    · assumption
  · intros
    apply AssemblyLisp.Apply.cdr
    · assumption
    · assumption
    · assumption
  · intros
    apply AssemblyLisp.Apply.read
    · assumption
    · assumption
    · exact spec.readErase (by assumption)
  · intros
    apply AssemblyLisp.Apply.print
    · assumption
    · assumption
    · exact spec.printErase (by assumption)

/-- Shared cost induction erases to the EXACT original Evcon, including all states,
results, collector order and ordered events. Only primitive source-interface soundness is used. -/
theorem evcon_cost_erases {effects : AssemblyLisp.PrimitiveEffects} {primitive : PrimitiveCostRelations}
    (spec : PrimitiveCostSpec effects primitive) {st out : AssemblyLisp.EvalState}
    {expression environment result : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    (source : EvconCost effects primitive st expression environment out result events cost) :
    AssemblyLisp.Evcon effects st expression environment out result events := by
  refine EvconCost.rec
    (motive_1:=fun st expression environment out result events _ _=>AssemblyLisp.Eval effects st expression environment out result events)
    (motive_2:=fun st expression environment out result events _ _=>AssemblyLisp.Evlis effects st expression environment out result events)
    (motive_3:=fun st expression environment out result events _ _=>AssemblyLisp.Evcon effects st expression environment out result events)
    (motive_4:=fun st function arguments environment out result events _ _=>AssemblyLisp.Apply effects st function arguments environment out result events)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  · intros
    exact AssemblyLisp.Eval.nil _ _
  · intros
    apply AssemblyLisp.Eval.symbol
    · assumption
    · exact assoc_cost_erases (by assumption)
  · intros
    apply AssemblyLisp.Eval.quoted
    · assumption
    · assumption
  · intros
    apply AssemblyLisp.Eval.conditional
    · assumption
    · assumption
  · intros
    apply AssemblyLisp.Eval.application
    · assumption
    · assumption
    · assumption
    · assumption
    · assumption
    · exact heap_collect_cost_erases (by assumption)
  · intros
    exact AssemblyLisp.Evlis.nil _ _
  · intros
    apply AssemblyLisp.Evlis.cons
    · assumption
    · assumption
    · assumption
    · assumption
  · intros
    apply AssemblyLisp.Evcon.selected
    · assumption
    · assumption
    · assumption
    · assumption
    · assumption
    · assumption
    · assumption
    · assumption
  · intros
    apply AssemblyLisp.Evcon.skipped
    · assumption
    · assumption
    · assumption
    · assumption
    · assumption
  · intros
    apply AssemblyLisp.Apply.anonymous
    · assumption
    · assumption
    · exact pairlis_cost_erases (by assumption)
    · assumption
    · assumption
    · assumption
  · intros
    apply AssemblyLisp.Apply.resolve
    · assumption
    · exact assoc_cost_erases (by assumption)
    · assumption
  · intros
    apply AssemblyLisp.Apply.eq
    · assumption
    · assumption
    · assumption
  · intros
    apply AssemblyLisp.Apply.cons
    · assumption
    · assumption
    · assumption
  · intros
    apply AssemblyLisp.Apply.atom
    · assumption
    · assumption
  · intros
    apply AssemblyLisp.Apply.car
    · assumption
    · assumption
    · assumption
  · intros
    apply AssemblyLisp.Apply.cdr
    · assumption
    · assumption
    · assumption
  · intros
    apply AssemblyLisp.Apply.read
    · assumption
    · assumption
    · exact spec.readErase (by assumption)
  · intros
    apply AssemblyLisp.Apply.print
    · assumption
    · assumption
    · exact spec.printErase (by assumption)

/-- Shared cost induction erases to the EXACT original Apply, including all states,
results, collector order and ordered events. Only primitive source-interface soundness is used. -/
theorem apply_cost_erases {effects : AssemblyLisp.PrimitiveEffects} {primitive : PrimitiveCostRelations}
    (spec : PrimitiveCostSpec effects primitive) {st out : AssemblyLisp.EvalState}
    {function arguments environment result : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    (source : ApplyCost effects primitive st function arguments environment out result events cost) :
    AssemblyLisp.Apply effects st function arguments environment out result events := by
  refine ApplyCost.rec
    (motive_1:=fun st expression environment out result events _ _=>AssemblyLisp.Eval effects st expression environment out result events)
    (motive_2:=fun st expression environment out result events _ _=>AssemblyLisp.Evlis effects st expression environment out result events)
    (motive_3:=fun st expression environment out result events _ _=>AssemblyLisp.Evcon effects st expression environment out result events)
    (motive_4:=fun st function arguments environment out result events _ _=>AssemblyLisp.Apply effects st function arguments environment out result events)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  · intros
    exact AssemblyLisp.Eval.nil _ _
  · intros
    apply AssemblyLisp.Eval.symbol
    · assumption
    · exact assoc_cost_erases (by assumption)
  · intros
    apply AssemblyLisp.Eval.quoted
    · assumption
    · assumption
  · intros
    apply AssemblyLisp.Eval.conditional
    · assumption
    · assumption
  · intros
    apply AssemblyLisp.Eval.application
    · assumption
    · assumption
    · assumption
    · assumption
    · assumption
    · exact heap_collect_cost_erases (by assumption)
  · intros
    exact AssemblyLisp.Evlis.nil _ _
  · intros
    apply AssemblyLisp.Evlis.cons
    · assumption
    · assumption
    · assumption
    · assumption
  · intros
    apply AssemblyLisp.Evcon.selected
    · assumption
    · assumption
    · assumption
    · assumption
    · assumption
    · assumption
    · assumption
    · assumption
  · intros
    apply AssemblyLisp.Evcon.skipped
    · assumption
    · assumption
    · assumption
    · assumption
    · assumption
  · intros
    apply AssemblyLisp.Apply.anonymous
    · assumption
    · assumption
    · exact pairlis_cost_erases (by assumption)
    · assumption
    · assumption
    · assumption
  · intros
    apply AssemblyLisp.Apply.resolve
    · assumption
    · exact assoc_cost_erases (by assumption)
    · assumption
  · intros
    apply AssemblyLisp.Apply.eq
    · assumption
    · assumption
    · assumption
  · intros
    apply AssemblyLisp.Apply.cons
    · assumption
    · assumption
    · assumption
  · intros
    apply AssemblyLisp.Apply.atom
    · assumption
    · assumption
  · intros
    apply AssemblyLisp.Apply.car
    · assumption
    · assumption
    · assumption
  · intros
    apply AssemblyLisp.Apply.cdr
    · assumption
    · assumption
    · assumption
  · intros
    apply AssemblyLisp.Apply.read
    · assumption
    · assumption
    · exact spec.readErase (by assumption)
  · intros
    apply AssemblyLisp.Apply.print
    · assumption
    · assumption
    · exact spec.printErase (by assumption)

/-- Every original finite Eval supplies a finite shared cost certificate, under
ONLY the stated finite READ/PRINT source-cost contracts. No recursive machine run is used. -/
theorem eval_cost_exists {effects : AssemblyLisp.PrimitiveEffects} {primitive : PrimitiveCostRelations}
    (spec : PrimitiveCostSpec effects primitive) {st out : AssemblyLisp.EvalState}
    {expression environment result : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyLisp.Eval effects st expression environment out result events) :
    ∃ cost, EvalCost effects primitive st expression environment out result events cost := by
  refine AssemblyLisp.Eval.rec
    (motive_1:=fun st expression environment out result events _=>∃cost,EvalCost effects primitive st expression environment out result events cost)
    (motive_2:=fun st expression environment out result events _=>∃cost,EvlisCost effects primitive st expression environment out result events cost)
    (motive_3:=fun st expression environment out result events _=>∃cost,EvconCost effects primitive st expression environment out result events cost)
    (motive_4:=fun st function arguments environment out result events _=>∃cost,ApplyCost effects primitive st function arguments environment out result events cost)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  · intros
    exact ⟨1,EvalCost.nil _ _⟩
  · intros
    obtain ⟨localCost,localCertificate⟩:=assoc_cost_exists (by assumption)
    refine ⟨1+localCost, EvalCost.symbol (lookupCost:=localCost) ?_ localCertificate⟩ <;> assumption
  · intros
    exact ⟨_, EvalCost.quoted (by assumption) (by assumption)⟩
  · intros
    rcases ‹∃ cost, EvconCost effects primitive _ _ _ _ _ _ cost› with ⟨_,_⟩
    exact ⟨_, EvalCost.conditional (by assumption) (by assumption)⟩
  · intros
    rcases ‹∃ cost, EvlisCost effects primitive _ _ _ _ _ _ cost› with ⟨_,_⟩
    rcases ‹∃ cost, ApplyCost effects primitive _ _ _ _ _ _ _ cost› with ⟨_,_⟩
    obtain ⟨localCost,localCertificate⟩:=heap_collect_cost_exists (by assumption)
    exact ⟨_, EvalCost.application (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)⟩
  · intros
    exact ⟨1,EvlisCost.nil _ _⟩
  · intros
    rcases ‹∃ cost, EvalCost effects primitive _ _ _ _ _ _ cost› with ⟨_,_⟩
    rcases ‹∃ cost, EvlisCost effects primitive _ _ _ _ _ _ cost› with ⟨_,_⟩
    exact ⟨_, EvlisCost.cons (by assumption) (by assumption) (by assumption) (by assumption)⟩
  · intros
    rename_i predicateIH bodyIH
    obtain ⟨predicateCost,predicateCertificate⟩:=predicateIH
    obtain ⟨bodyCost,bodyCertificate⟩:=bodyIH
    exact ⟨_, EvconCost.selected (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)⟩
  · intros
    rcases ‹∃ cost, EvalCost effects primitive _ _ _ _ _ _ cost› with ⟨_,_⟩
    rcases ‹∃ cost, EvconCost effects primitive _ _ _ _ _ _ cost› with ⟨_,_⟩
    exact ⟨_, EvconCost.skipped (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)⟩
  · intros
    rcases ‹∃ cost, EvalCost effects primitive _ _ _ _ _ _ cost› with ⟨_,_⟩
    obtain ⟨localCost,localCertificate⟩:=pairlis_cost_exists (by assumption)
    exact ⟨_, ApplyCost.anonymous (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)⟩
  · intros
    rcases ‹∃ cost, ApplyCost effects primitive _ _ _ _ _ _ _ cost› with ⟨_,_⟩
    obtain ⟨localCost,localCertificate⟩:=assoc_cost_exists (by assumption)
    exact ⟨_, ApplyCost.resolve (by assumption) (by assumption) (by assumption)⟩
  · intros
    exact ⟨_, ApplyCost.eq (by assumption) (by assumption) (by assumption)⟩
  · intros
    exact ⟨_, ApplyCost.cons (by assumption) (by assumption) (by assumption)⟩
  · intros
    exact ⟨_, ApplyCost.atom (by assumption) (by assumption)⟩
  · intros
    exact ⟨_, ApplyCost.car (by assumption) (by assumption) (by assumption)⟩
  · intros
    exact ⟨_, ApplyCost.cdr (by assumption) (by assumption) (by assumption)⟩
  · intros
    obtain ⟨localCost,localCertificate⟩:=spec.readCost (by assumption)
    exact ⟨_, ApplyCost.read (by assumption) (by assumption) (by assumption)⟩
  · intros
    obtain ⟨localCost,localCertificate⟩:=spec.printCost (by assumption)
    exact ⟨_, ApplyCost.print (by assumption) (by assumption) (by assumption)⟩

/-- Every original finite Evlis supplies a finite shared cost certificate, under
ONLY the stated finite READ/PRINT source-cost contracts. No recursive machine run is used. -/
theorem evlis_cost_exists {effects : AssemblyLisp.PrimitiveEffects} {primitive : PrimitiveCostRelations}
    (spec : PrimitiveCostSpec effects primitive) {st out : AssemblyLisp.EvalState}
    {expression environment result : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyLisp.Evlis effects st expression environment out result events) :
    ∃ cost, EvlisCost effects primitive st expression environment out result events cost := by
  refine AssemblyLisp.Evlis.rec
    (motive_1:=fun st expression environment out result events _=>∃cost,EvalCost effects primitive st expression environment out result events cost)
    (motive_2:=fun st expression environment out result events _=>∃cost,EvlisCost effects primitive st expression environment out result events cost)
    (motive_3:=fun st expression environment out result events _=>∃cost,EvconCost effects primitive st expression environment out result events cost)
    (motive_4:=fun st function arguments environment out result events _=>∃cost,ApplyCost effects primitive st function arguments environment out result events cost)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  · intros
    exact ⟨1,EvalCost.nil _ _⟩
  · intros
    obtain ⟨localCost,localCertificate⟩:=assoc_cost_exists (by assumption)
    refine ⟨1+localCost, EvalCost.symbol (lookupCost:=localCost) ?_ localCertificate⟩ <;> assumption
  · intros
    exact ⟨_, EvalCost.quoted (by assumption) (by assumption)⟩
  · intros
    rcases ‹∃ cost, EvconCost effects primitive _ _ _ _ _ _ cost› with ⟨_,_⟩
    exact ⟨_, EvalCost.conditional (by assumption) (by assumption)⟩
  · intros
    rcases ‹∃ cost, EvlisCost effects primitive _ _ _ _ _ _ cost› with ⟨_,_⟩
    rcases ‹∃ cost, ApplyCost effects primitive _ _ _ _ _ _ _ cost› with ⟨_,_⟩
    obtain ⟨localCost,localCertificate⟩:=heap_collect_cost_exists (by assumption)
    exact ⟨_, EvalCost.application (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)⟩
  · intros
    exact ⟨1,EvlisCost.nil _ _⟩
  · intros
    rcases ‹∃ cost, EvalCost effects primitive _ _ _ _ _ _ cost› with ⟨_,_⟩
    rcases ‹∃ cost, EvlisCost effects primitive _ _ _ _ _ _ cost› with ⟨_,_⟩
    exact ⟨_, EvlisCost.cons (by assumption) (by assumption) (by assumption) (by assumption)⟩
  · intros
    rename_i predicateIH bodyIH
    obtain ⟨predicateCost,predicateCertificate⟩:=predicateIH
    obtain ⟨bodyCost,bodyCertificate⟩:=bodyIH
    exact ⟨_, EvconCost.selected (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)⟩
  · intros
    rcases ‹∃ cost, EvalCost effects primitive _ _ _ _ _ _ cost› with ⟨_,_⟩
    rcases ‹∃ cost, EvconCost effects primitive _ _ _ _ _ _ cost› with ⟨_,_⟩
    exact ⟨_, EvconCost.skipped (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)⟩
  · intros
    rcases ‹∃ cost, EvalCost effects primitive _ _ _ _ _ _ cost› with ⟨_,_⟩
    obtain ⟨localCost,localCertificate⟩:=pairlis_cost_exists (by assumption)
    exact ⟨_, ApplyCost.anonymous (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)⟩
  · intros
    rcases ‹∃ cost, ApplyCost effects primitive _ _ _ _ _ _ _ cost› with ⟨_,_⟩
    obtain ⟨localCost,localCertificate⟩:=assoc_cost_exists (by assumption)
    exact ⟨_, ApplyCost.resolve (by assumption) (by assumption) (by assumption)⟩
  · intros
    exact ⟨_, ApplyCost.eq (by assumption) (by assumption) (by assumption)⟩
  · intros
    exact ⟨_, ApplyCost.cons (by assumption) (by assumption) (by assumption)⟩
  · intros
    exact ⟨_, ApplyCost.atom (by assumption) (by assumption)⟩
  · intros
    exact ⟨_, ApplyCost.car (by assumption) (by assumption) (by assumption)⟩
  · intros
    exact ⟨_, ApplyCost.cdr (by assumption) (by assumption) (by assumption)⟩
  · intros
    obtain ⟨localCost,localCertificate⟩:=spec.readCost (by assumption)
    exact ⟨_, ApplyCost.read (by assumption) (by assumption) (by assumption)⟩
  · intros
    obtain ⟨localCost,localCertificate⟩:=spec.printCost (by assumption)
    exact ⟨_, ApplyCost.print (by assumption) (by assumption) (by assumption)⟩

/-- Every original finite Evcon supplies a finite shared cost certificate, under
ONLY the stated finite READ/PRINT source-cost contracts. No recursive machine run is used. -/
theorem evcon_cost_exists {effects : AssemblyLisp.PrimitiveEffects} {primitive : PrimitiveCostRelations}
    (spec : PrimitiveCostSpec effects primitive) {st out : AssemblyLisp.EvalState}
    {expression environment result : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyLisp.Evcon effects st expression environment out result events) :
    ∃ cost, EvconCost effects primitive st expression environment out result events cost := by
  refine AssemblyLisp.Evcon.rec
    (motive_1:=fun st expression environment out result events _=>∃cost,EvalCost effects primitive st expression environment out result events cost)
    (motive_2:=fun st expression environment out result events _=>∃cost,EvlisCost effects primitive st expression environment out result events cost)
    (motive_3:=fun st expression environment out result events _=>∃cost,EvconCost effects primitive st expression environment out result events cost)
    (motive_4:=fun st function arguments environment out result events _=>∃cost,ApplyCost effects primitive st function arguments environment out result events cost)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  · intros
    exact ⟨1,EvalCost.nil _ _⟩
  · intros
    obtain ⟨localCost,localCertificate⟩:=assoc_cost_exists (by assumption)
    refine ⟨1+localCost, EvalCost.symbol (lookupCost:=localCost) ?_ localCertificate⟩ <;> assumption
  · intros
    exact ⟨_, EvalCost.quoted (by assumption) (by assumption)⟩
  · intros
    rcases ‹∃ cost, EvconCost effects primitive _ _ _ _ _ _ cost› with ⟨_,_⟩
    exact ⟨_, EvalCost.conditional (by assumption) (by assumption)⟩
  · intros
    rcases ‹∃ cost, EvlisCost effects primitive _ _ _ _ _ _ cost› with ⟨_,_⟩
    rcases ‹∃ cost, ApplyCost effects primitive _ _ _ _ _ _ _ cost› with ⟨_,_⟩
    obtain ⟨localCost,localCertificate⟩:=heap_collect_cost_exists (by assumption)
    exact ⟨_, EvalCost.application (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)⟩
  · intros
    exact ⟨1,EvlisCost.nil _ _⟩
  · intros
    rcases ‹∃ cost, EvalCost effects primitive _ _ _ _ _ _ cost› with ⟨_,_⟩
    rcases ‹∃ cost, EvlisCost effects primitive _ _ _ _ _ _ cost› with ⟨_,_⟩
    exact ⟨_, EvlisCost.cons (by assumption) (by assumption) (by assumption) (by assumption)⟩
  · intros
    rename_i predicateIH bodyIH
    obtain ⟨predicateCost,predicateCertificate⟩:=predicateIH
    obtain ⟨bodyCost,bodyCertificate⟩:=bodyIH
    exact ⟨_, EvconCost.selected (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)⟩
  · intros
    rcases ‹∃ cost, EvalCost effects primitive _ _ _ _ _ _ cost› with ⟨_,_⟩
    rcases ‹∃ cost, EvconCost effects primitive _ _ _ _ _ _ cost› with ⟨_,_⟩
    exact ⟨_, EvconCost.skipped (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)⟩
  · intros
    rcases ‹∃ cost, EvalCost effects primitive _ _ _ _ _ _ cost› with ⟨_,_⟩
    obtain ⟨localCost,localCertificate⟩:=pairlis_cost_exists (by assumption)
    exact ⟨_, ApplyCost.anonymous (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)⟩
  · intros
    rcases ‹∃ cost, ApplyCost effects primitive _ _ _ _ _ _ _ cost› with ⟨_,_⟩
    obtain ⟨localCost,localCertificate⟩:=assoc_cost_exists (by assumption)
    exact ⟨_, ApplyCost.resolve (by assumption) (by assumption) (by assumption)⟩
  · intros
    exact ⟨_, ApplyCost.eq (by assumption) (by assumption) (by assumption)⟩
  · intros
    exact ⟨_, ApplyCost.cons (by assumption) (by assumption) (by assumption)⟩
  · intros
    exact ⟨_, ApplyCost.atom (by assumption) (by assumption)⟩
  · intros
    exact ⟨_, ApplyCost.car (by assumption) (by assumption) (by assumption)⟩
  · intros
    exact ⟨_, ApplyCost.cdr (by assumption) (by assumption) (by assumption)⟩
  · intros
    obtain ⟨localCost,localCertificate⟩:=spec.readCost (by assumption)
    exact ⟨_, ApplyCost.read (by assumption) (by assumption) (by assumption)⟩
  · intros
    obtain ⟨localCost,localCertificate⟩:=spec.printCost (by assumption)
    exact ⟨_, ApplyCost.print (by assumption) (by assumption) (by assumption)⟩

/-- Every original finite Apply supplies a finite shared cost certificate, under
ONLY the stated finite READ/PRINT source-cost contracts. No recursive machine run is used. -/
theorem apply_cost_exists {effects : AssemblyLisp.PrimitiveEffects} {primitive : PrimitiveCostRelations}
    (spec : PrimitiveCostSpec effects primitive) {st out : AssemblyLisp.EvalState}
    {function arguments environment result : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyLisp.Apply effects st function arguments environment out result events) :
    ∃ cost, ApplyCost effects primitive st function arguments environment out result events cost := by
  refine AssemblyLisp.Apply.rec
    (motive_1:=fun st expression environment out result events _=>∃cost,EvalCost effects primitive st expression environment out result events cost)
    (motive_2:=fun st expression environment out result events _=>∃cost,EvlisCost effects primitive st expression environment out result events cost)
    (motive_3:=fun st expression environment out result events _=>∃cost,EvconCost effects primitive st expression environment out result events cost)
    (motive_4:=fun st function arguments environment out result events _=>∃cost,ApplyCost effects primitive st function arguments environment out result events cost)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  · intros
    exact ⟨1,EvalCost.nil _ _⟩
  · intros
    obtain ⟨localCost,localCertificate⟩:=assoc_cost_exists (by assumption)
    refine ⟨1+localCost, EvalCost.symbol (lookupCost:=localCost) ?_ localCertificate⟩ <;> assumption
  · intros
    exact ⟨_, EvalCost.quoted (by assumption) (by assumption)⟩
  · intros
    rcases ‹∃ cost, EvconCost effects primitive _ _ _ _ _ _ cost› with ⟨_,_⟩
    exact ⟨_, EvalCost.conditional (by assumption) (by assumption)⟩
  · intros
    rcases ‹∃ cost, EvlisCost effects primitive _ _ _ _ _ _ cost› with ⟨_,_⟩
    rcases ‹∃ cost, ApplyCost effects primitive _ _ _ _ _ _ _ cost› with ⟨_,_⟩
    obtain ⟨localCost,localCertificate⟩:=heap_collect_cost_exists (by assumption)
    exact ⟨_, EvalCost.application (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)⟩
  · intros
    exact ⟨1,EvlisCost.nil _ _⟩
  · intros
    rcases ‹∃ cost, EvalCost effects primitive _ _ _ _ _ _ cost› with ⟨_,_⟩
    rcases ‹∃ cost, EvlisCost effects primitive _ _ _ _ _ _ cost› with ⟨_,_⟩
    exact ⟨_, EvlisCost.cons (by assumption) (by assumption) (by assumption) (by assumption)⟩
  · intros
    rename_i predicateIH bodyIH
    obtain ⟨predicateCost,predicateCertificate⟩:=predicateIH
    obtain ⟨bodyCost,bodyCertificate⟩:=bodyIH
    exact ⟨_, EvconCost.selected (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)⟩
  · intros
    rcases ‹∃ cost, EvalCost effects primitive _ _ _ _ _ _ cost› with ⟨_,_⟩
    rcases ‹∃ cost, EvconCost effects primitive _ _ _ _ _ _ cost› with ⟨_,_⟩
    exact ⟨_, EvconCost.skipped (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)⟩
  · intros
    rcases ‹∃ cost, EvalCost effects primitive _ _ _ _ _ _ cost› with ⟨_,_⟩
    obtain ⟨localCost,localCertificate⟩:=pairlis_cost_exists (by assumption)
    exact ⟨_, ApplyCost.anonymous (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)⟩
  · intros
    rcases ‹∃ cost, ApplyCost effects primitive _ _ _ _ _ _ _ cost› with ⟨_,_⟩
    obtain ⟨localCost,localCertificate⟩:=assoc_cost_exists (by assumption)
    exact ⟨_, ApplyCost.resolve (by assumption) (by assumption) (by assumption)⟩
  · intros
    exact ⟨_, ApplyCost.eq (by assumption) (by assumption) (by assumption)⟩
  · intros
    exact ⟨_, ApplyCost.cons (by assumption) (by assumption) (by assumption)⟩
  · intros
    exact ⟨_, ApplyCost.atom (by assumption) (by assumption)⟩
  · intros
    exact ⟨_, ApplyCost.car (by assumption) (by assumption) (by assumption)⟩
  · intros
    exact ⟨_, ApplyCost.cdr (by assumption) (by assumption) (by assumption)⟩
  · intros
    obtain ⟨localCost,localCertificate⟩:=spec.readCost (by assumption)
    exact ⟨_, ApplyCost.read (by assumption) (by assumption) (by assumption)⟩
  · intros
    obtain ⟨localCost,localCertificate⟩:=spec.printCost (by assumption)
    exact ⟨_, ApplyCost.print (by assumption) (by assumption) (by assumption)⟩

/-- Every finite Eval certificate includes its actual positive native entry cost. -/
theorem eval_cost_positive {effects : AssemblyLisp.PrimitiveEffects} {primitive : PrimitiveCostRelations}
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    (source : EvalCost effects primitive st expression environment out result events cost) : 0<cost := by
  cases source <;> omega

/-- Every finite Evlis certificate includes its actual positive native entry cost. -/
theorem evlis_cost_positive {effects : AssemblyLisp.PrimitiveEffects} {primitive : PrimitiveCostRelations}
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    (source : EvlisCost effects primitive st expression environment out result events cost) : 0<cost := by
  cases source <;> omega

/-- Every finite Evcon certificate includes its actual positive native entry cost. -/
theorem evcon_cost_positive {effects : AssemblyLisp.PrimitiveEffects} {primitive : PrimitiveCostRelations}
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    (source : EvconCost effects primitive st expression environment out result events cost) : 0<cost := by
  cases source <;> omega

/-- Every finite Apply certificate includes its actual positive native entry cost. -/
theorem apply_cost_positive {effects : AssemblyLisp.PrimitiveEffects} {primitive : PrimitiveCostRelations}
    {st out : AssemblyLisp.EvalState} {function arguments environment result : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    (source : ApplyCost effects primitive st function arguments environment out result events cost) : 0<cost := by
  cases source <;> omega

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.eval_cost_erases
#print axioms SectorLisp.WasmBridge.evlis_cost_erases
#print axioms SectorLisp.WasmBridge.evcon_cost_erases
#print axioms SectorLisp.WasmBridge.apply_cost_erases
#print axioms SectorLisp.WasmBridge.eval_cost_exists
#print axioms SectorLisp.WasmBridge.evlis_cost_exists
#print axioms SectorLisp.WasmBridge.evcon_cost_exists
#print axioms SectorLisp.WasmBridge.apply_cost_exists

#print axioms SectorLisp.WasmBridge.eval_cost_positive

#print axioms SectorLisp.WasmBridge.evlis_cost_positive

#print axioms SectorLisp.WasmBridge.evcon_cost_positive

#print axioms SectorLisp.WasmBridge.apply_cost_positive
