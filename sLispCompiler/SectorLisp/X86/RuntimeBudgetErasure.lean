import SectorLisp.X86.RuntimeBudgetResources
import SectorLisp.AssemblyConcreteStackProjection

namespace SectorLisp.X86

open AssemblyConcrete AssemblyPrinter

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- All18 resource rules preserve the original stack-budget semantics.
Local capacity/name/scratch conditions are erased; real finite READ/PRINT
certificates supply the corresponding original semantic effects. No execution
or satisfaction of an arbitrary policy is asserted by this erasure proof. -/
macro "runtime_budget_erasure_branches" : tactic => `(tactic| (
  next =>
    intro st environment
    exact EvalStackBudget.nil st environment
  next =>
    intro st symbol environment result nonNil lookup
    exact EvalStackBudget.symbol nonNil lookup
  next =>
    intro st address arguments environment value rest expressionCell argumentCell
    exact EvalStackBudget.quoted expressionCell argumentCell
  next =>
    intro st out address clauses environment result events reserve expressionCell conditional conditionalIH
    exact EvalStackBudget.conditional expressionCell conditionalIH
  next =>
    intro st st1 st2 address function arguments environment values result firstEvents secondEvents heap next root evlisReserve applyReserve
      expressionCell notQuote notCond sequenced applied collected gcBounds sequencedIH appliedIH
    exact EvalStackBudget.application expressionCell notQuote notCond sequencedIH appliedIH
      collected
  next =>
    intro st environment
    exact EvlisStackBudget.nil st environment
  next =>
    intro st st1 st2 arguments expression savedTail environment value values firstEvents secondEvents headReserve tailReserve
      nonNil fields evaluated remaining capacity evaluatedIH remainingIH
    exact EvlisStackBudget.cons nonNil fields evaluatedIH remainingIH
  next =>
    intro st st1 st2 clauses clause rest test payload environment predicate currentClause currentRest ignored
      bodyTail body bodyRest result firstEvents secondEvents predicateReserve bodyReserve clausesCell testCell tested positive
      currentCell currentFields bodyFields chosen testedIH chosenIH
    exact EvconStackBudget.selected clausesCell testCell testedIH positive currentCell currentFields bodyFields chosenIH
  next =>
    intro st st1 st2 clauses clause rest test payload environment ignored tail result firstEvents secondEvents predicateReserve bodyReserve
      clausesCell testCell tested currentCell remaining testedIH remainingIH
    exact EvconStackBudget.skipped clausesCell testCell testedIH currentCell remainingIH
  next =>
    intro st data out address arguments environment tag functionTail parameters savedBodyTail ignored bodyTail body rest
      extended result events bodyReserve functionCell parameterCell paired currentTail currentBody evaluated capacity evaluatedIH
    exact ApplyStackBudget.anonymous functionCell parameterCell paired currentTail currentBody evaluatedIH
  next =>
    intro st out symbol arguments environment function result events applyReserve kind lookup applied appliedIH
    exact ApplyStackBudget.resolve kind lookup appliedIH
  next =>
    intro st symbol arguments environment p tail q rest kind fields tailFields
    exact ApplyStackBudget.eq kind fields tailFields
  next =>
    intro st symbol arguments environment p tail q rest kind fields tailFields capacity
    exact ApplyStackBudget.cons kind fields tailFields
  next =>
    intro st symbol arguments environment p rest kind fields
    exact ApplyStackBudget.atom kind fields
  next =>
    intro st symbol arguments environment p rest x y kind fields objectFields
    exact ApplyStackBudget.car kind fields objectFields
  next =>
    intro st symbol arguments environment p rest x y kind fields objectFields
    exact ApplyStackBudget.cdr kind fields objectFields
  next =>
    intro st out symbol arguments environment p rest result events kind fields fits bounds
    obtain ⟨budget,certificate,bounded⟩ := fits
    exact ApplyStackBudget.read kind fields (read_effect_stack_erases certificate)
  next =>
    intro st out symbol arguments environment p rest result events kind fields fits
    obtain ⟨reserve,certificate,bounded⟩ := fits
    exact ApplyStackBudget.print kind fields (print_effect_stack_erases certificate)
))

/-- Resource-annotated Eval retains the exact original reserve and states. -/
theorem runtime_eval_budget_erases {policy : StackPolicy} {limit : Nat}
    {st out : RuntimeEvalState} {expression environment result : Ptr} {events : List BiosEvent} {reserve : Nat}
    (budget : RuntimeEvalBudget policy limit st expression environment out result events reserve) :
    EvalStackBudget policy readerMachineContext ⟨0,2⟩ st expression environment out result events reserve := by
  refine RuntimeEvalBudget.rec
    (motive_1 := fun st expression environment out result events reserve _ =>
      EvalStackBudget policy readerMachineContext ⟨0,2⟩ st expression environment out result events reserve)
    (motive_2 := fun st arguments environment out result events reserve _ =>
      EvlisStackBudget policy readerMachineContext ⟨0,2⟩ st arguments environment out result events reserve)
    (motive_3 := fun st clauses environment out result events reserve _ =>
      EvconStackBudget policy readerMachineContext ⟨0,2⟩ st clauses environment out result events reserve)
    (motive_4 := fun st function arguments environment out result events reserve _ =>
      ApplyStackBudget policy readerMachineContext ⟨0,2⟩ st function arguments environment out result events reserve)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ budget
  runtime_budget_erasure_branches

/-- Resource-annotated Evlis retains the exact original reserve and states. -/
theorem runtime_evlis_budget_erases {policy : StackPolicy} {limit : Nat}
    {st out : RuntimeEvalState} {arguments environment result : Ptr} {events : List BiosEvent} {reserve : Nat}
    (budget : RuntimeEvlisBudget policy limit st arguments environment out result events reserve) :
    EvlisStackBudget policy readerMachineContext ⟨0,2⟩ st arguments environment out result events reserve := by
  refine RuntimeEvlisBudget.rec
    (motive_1 := fun st expression environment out result events reserve _ =>
      EvalStackBudget policy readerMachineContext ⟨0,2⟩ st expression environment out result events reserve)
    (motive_2 := fun st arguments environment out result events reserve _ =>
      EvlisStackBudget policy readerMachineContext ⟨0,2⟩ st arguments environment out result events reserve)
    (motive_3 := fun st clauses environment out result events reserve _ =>
      EvconStackBudget policy readerMachineContext ⟨0,2⟩ st clauses environment out result events reserve)
    (motive_4 := fun st function arguments environment out result events reserve _ =>
      ApplyStackBudget policy readerMachineContext ⟨0,2⟩ st function arguments environment out result events reserve)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ budget
  runtime_budget_erasure_branches

/-- Resource-annotated Evcon retains the exact original reserve and states. -/
theorem runtime_evcon_budget_erases {policy : StackPolicy} {limit : Nat}
    {st out : RuntimeEvalState} {clauses environment result : Ptr} {events : List BiosEvent} {reserve : Nat}
    (budget : RuntimeEvconBudget policy limit st clauses environment out result events reserve) :
    EvconStackBudget policy readerMachineContext ⟨0,2⟩ st clauses environment out result events reserve := by
  refine RuntimeEvconBudget.rec
    (motive_1 := fun st expression environment out result events reserve _ =>
      EvalStackBudget policy readerMachineContext ⟨0,2⟩ st expression environment out result events reserve)
    (motive_2 := fun st arguments environment out result events reserve _ =>
      EvlisStackBudget policy readerMachineContext ⟨0,2⟩ st arguments environment out result events reserve)
    (motive_3 := fun st clauses environment out result events reserve _ =>
      EvconStackBudget policy readerMachineContext ⟨0,2⟩ st clauses environment out result events reserve)
    (motive_4 := fun st function arguments environment out result events reserve _ =>
      ApplyStackBudget policy readerMachineContext ⟨0,2⟩ st function arguments environment out result events reserve)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ budget
  runtime_budget_erasure_branches

/-- Resource-annotated Apply retains the exact original reserve and states. -/
theorem runtime_apply_budget_erases {policy : StackPolicy} {limit : Nat}
    {st out : RuntimeEvalState} {function arguments environment result : Ptr} {events : List BiosEvent} {reserve : Nat}
    (budget : RuntimeApplyBudget policy limit st function arguments environment out result events reserve) :
    ApplyStackBudget policy readerMachineContext ⟨0,2⟩ st function arguments environment out result events reserve := by
  refine RuntimeApplyBudget.rec
    (motive_1 := fun st expression environment out result events reserve _ =>
      EvalStackBudget policy readerMachineContext ⟨0,2⟩ st expression environment out result events reserve)
    (motive_2 := fun st arguments environment out result events reserve _ =>
      EvlisStackBudget policy readerMachineContext ⟨0,2⟩ st arguments environment out result events reserve)
    (motive_3 := fun st clauses environment out result events reserve _ =>
      EvconStackBudget policy readerMachineContext ⟨0,2⟩ st clauses environment out result events reserve)
    (motive_4 := fun st function arguments environment out result events reserve _ =>
      ApplyStackBudget policy readerMachineContext ⟨0,2⟩ st function arguments environment out result events reserve)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ budget
  runtime_budget_erasure_branches

/-- Erasing both annotations yields the existing full concrete Eval semantics. -/
theorem runtime_eval_budget_semantics {policy : StackPolicy} {limit : Nat}
    {st out : RuntimeEvalState} {expression environment result : Ptr} {events : List BiosEvent} {reserve : Nat}
    (budget : RuntimeEvalBudget policy limit st expression environment out result events reserve) :
    AssemblyConcrete.Eval readerMachineContext ⟨0,2⟩ st expression environment out result events :=
  eval_stack_budget_erases (runtime_eval_budget_erases budget)

/-- Erasing both annotations yields the existing full concrete Evlis semantics. -/
theorem runtime_evlis_budget_semantics {policy : StackPolicy} {limit : Nat}
    {st out : RuntimeEvalState} {arguments environment result : Ptr} {events : List BiosEvent} {reserve : Nat}
    (budget : RuntimeEvlisBudget policy limit st arguments environment out result events reserve) :
    AssemblyConcrete.Evlis readerMachineContext ⟨0,2⟩ st arguments environment out result events :=
  evlis_stack_budget_erases (runtime_evlis_budget_erases budget)

/-- Erasing both annotations yields the existing full concrete Evcon semantics. -/
theorem runtime_evcon_budget_semantics {policy : StackPolicy} {limit : Nat}
    {st out : RuntimeEvalState} {clauses environment result : Ptr} {events : List BiosEvent} {reserve : Nat}
    (budget : RuntimeEvconBudget policy limit st clauses environment out result events reserve) :
    AssemblyConcrete.Evcon readerMachineContext ⟨0,2⟩ st clauses environment out result events :=
  evcon_stack_budget_erases (runtime_evcon_budget_erases budget)

/-- Erasing both annotations yields the existing full concrete Apply semantics. -/
theorem runtime_apply_budget_semantics {policy : StackPolicy} {limit : Nat}
    {st out : RuntimeEvalState} {function arguments environment result : Ptr} {events : List BiosEvent} {reserve : Nat}
    (budget : RuntimeApplyBudget policy limit st function arguments environment out result events reserve) :
    AssemblyConcrete.Apply readerMachineContext ⟨0,2⟩ st function arguments environment out result events :=
  apply_stack_budget_erases (runtime_apply_budget_erases budget)

end SectorLisp.X86

#print axioms SectorLisp.X86.runtime_eval_budget_erases
#print axioms SectorLisp.X86.runtime_evlis_budget_erases
#print axioms SectorLisp.X86.runtime_evcon_budget_erases
#print axioms SectorLisp.X86.runtime_apply_budget_erases
#print axioms SectorLisp.X86.runtime_eval_budget_semantics
#print axioms SectorLisp.X86.runtime_evlis_budget_semantics
#print axioms SectorLisp.X86.runtime_evcon_budget_semantics
#print axioms SectorLisp.X86.runtime_apply_budget_semantics
