import SectorLisp.X86.RuntimeResourceBudget
import SectorLisp.X86.RuntimeGoalReserveMonotonicity
import SectorLisp.X86.RuntimeSymbolFirstReturnRefinement
import SectorLisp.X86.RuntimeQuoteFirstReturnRefinement
import SectorLisp.X86.RuntimeEvconFirstReturnRefinement
import SectorLisp.X86.RuntimeEvlisConsFirstReturnRefinement
import SectorLisp.X86.RuntimeEvalApplicationFirstReturnRefinement
import SectorLisp.X86.RuntimePureFirstReturnRefinement
import SectorLisp.X86.RuntimeResolveFirstReturnRefinement
import SectorLisp.X86.RuntimeAnonymousFirstReturnRefinement
import SectorLisp.X86.RuntimePrintFirstReturnRefinement
import SectorLisp.X86.RuntimeReadKindFirstReturnRefinement

namespace SectorLisp.X86

open AssemblyConcrete AssemblyPrinter

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- All eighteen handlers use the actual branch machine lemmas. Every Eval,
Evlis, Evcon and Apply child pair is supplied by the four-motive resource
recursor. Concrete child semantics come from resource-budget erasure. The
firmware terms and still-open general reader backward theorem are explicit
syntax arguments; no branch-correctness or successful child oracle is added. -/
macro "runtime_resource_first_return_branches" "(" readerFirmware:term "," printFirmware:term ","
    readerBackward:term ")" : tactic => `(tactic| (
  next =>
    intro st environment
    exact runtime_eval_nil_first_return_refines
  next =>
    intro st symbol environment result nonNil lookup
    exact runtime_eval_symbol_first_return_refines nonNil lookup
  next =>
    intro st address arguments environment value rest expressionCell argumentCell
    exact runtime_eval_quote_first_return_refines expressionCell argumentCell
  next =>
    intro st out address clauses environment result events reserve expressionCell conditional conditionalIH
    exact runtime_eval_first_return_pair_reserve_mono (Nat.le_max_right 16 reserve)
      (runtime_eval_cond_first_return_refines_of_evcon expressionCell conditionalIH)
  next =>
    intro st st1 st2 address function arguments environment values result firstEvents secondEvents heap next root evlisReserve applyReserve
      expressionCell notQuote notCond sequenced applied collected gcFit capacity sequencedIH appliedIH
    have evlisSemantic := runtime_evlis_resource_budget_semantics sequenced
    have applySemantic := runtime_apply_resource_budget_semantics applied
    exact runtime_eval_application_first_return_refines_of_callees expressionCell notQuote notCond
      evlisSemantic applySemantic collected gcFit capacity sequencedIH appliedIH
  next =>
    intro st environment
    exact runtime_evlis_nil_first_return_refines
  next =>
    intro st st1 st2 arguments expression savedTail environment value values firstEvents secondEvents headReserve tailReserve
      nonNil fields evaluated remaining capacity evaluatedIH remainingIH
    have headSemantic := runtime_eval_resource_budget_semantics evaluated
    have tailSemantic := runtime_evlis_resource_budget_semantics remaining
    exact runtime_evlis_cons_first_return_refines_of_callees nonNil fields headSemantic tailSemantic
      capacity evaluatedIH remainingIH
  next =>
    intro st st1 st2 clauses clause rest test payload environment predicate currentClause currentRest ignored
      bodyTail body bodyRest result firstEvents secondEvents predicateReserve bodyReserve clausesCell testCell tested positive
      currentCell currentFields bodyFields chosen testedIH chosenIH
    have predicateSemantic := runtime_eval_resource_budget_semantics tested
    have bodySemantic := runtime_eval_resource_budget_semantics chosen
    refine ⟨?_,?_⟩
    · exact runtime_evcon_selected_first_return_goal_of_callees clausesCell testCell predicateSemantic positive
        currentCell currentFields bodyFields bodySemantic testedIH.1 testedIH.2 chosenIH.1 chosenIH.2
    · exact runtime_evcon_selected_observed_goal_of_callees clausesCell testCell predicateSemantic positive
        currentCell currentFields bodyFields testedIH.2 chosenIH.2
  next =>
    intro st st1 st2 clauses clause rest test payload environment ignored tail result firstEvents secondEvents predicateReserve bodyReserve
      clausesCell testCell tested currentCell remaining testedIH remainingIH
    have predicateSemantic := runtime_eval_resource_budget_semantics tested
    have tailSemantic := runtime_evcon_resource_budget_semantics remaining
    refine ⟨?_,?_⟩
    · exact runtime_evcon_skipped_first_return_goal_of_callees clausesCell testCell predicateSemantic currentCell
        tailSemantic testedIH.1 testedIH.2 remainingIH.1 remainingIH.2
    · exact runtime_evcon_skipped_observed_goal_of_callees clausesCell testCell predicateSemantic currentCell
        testedIH.2 remainingIH.2
  next =>
    intro st data out address arguments environment tag functionTail parameters savedBodyTail ignored bodyTail body rest
      extended result events bodyReserve functionCell parameterCell paired currentTail currentBody evaluated capacity evaluatedIH
    exact runtime_apply_anonymous_first_return_refines_of_body functionCell parameterCell paired currentTail currentBody
      capacity evaluatedIH
  next =>
    intro st out symbol arguments environment function result events applyReserve kind lookup applied appliedIH
    exact runtime_apply_resolve_first_return_refines_of_callee kind lookup appliedIH
  next =>
    intro st symbol arguments environment p tail q rest kind fields tailFields
    exact runtime_apply_eq_first_return_refines kind fields tailFields
  next =>
    intro st symbol arguments environment p tail q rest kind fields tailFields capacity
    exact runtime_apply_cons_first_return_refines readerMachineContext ⟨0,2⟩ kind fields tailFields capacity
  next =>
    intro st symbol arguments environment p rest kind fields
    exact runtime_apply_atom_first_return_refines kind fields
  next =>
    intro st symbol arguments environment p rest x y kind fields objectFields
    exact runtime_apply_car_first_return_refines kind fields objectFields
  next =>
    intro st symbol arguments environment p rest x y kind fields objectFields
    exact runtime_apply_cdr_first_return_refines kind fields objectFields
  next =>
    intro st out symbol arguments environment p rest result events kind fields fits bounds
    exact runtime_apply_read_kind_first_return_refines_of_reader $readerFirmware $readerBackward kind fields fits bounds
  next =>
    intro st out symbol arguments environment p rest result events kind fields fits
    exact runtime_apply_print_kind_first_return_refines $printFirmware kind fields fits
))

/-- Complete Eval evaluator recursion for finite semantic resource budgets:
real first-return existence and universal actual-return correctness share the
exact entry reserve. All evaluator recursive IHs are discharged by the real
mutual recursor. The general reader backward theorem remains explicit and
unproved; firmware assumptions and initial resource/invariant contracts remain
visible. This conditional draft does not seal full reader/GC/binary refinement. -/
theorem runtime_eval_resource_first_return_refines
    (readerFirmware : ReaderFirmwareEnvironment) (printFirmware : PrintObservedFirmwareEnvironment)
    {policy : StackPolicy} {limit : Nat} (readerBackward : ReaderUniformObservedRefinement limit)
    {st out : RuntimeEvalState} {expression environment result : Ptr}
    {events : List BiosEvent} {reserve : Nat}
    (budget : RuntimeEvalResourceBudget policy limit st expression environment out result events reserve) :
    RuntimeEvalFirstReturnGoal st out limit reserve expression environment result events ∧
      RuntimeEvalObservedGoal st out limit reserve expression environment result events := by
  refine RuntimeEvalResourceBudget.rec
    (motive_1 := fun st expression environment out result events reserve _ =>
      RuntimeEvalFirstReturnGoal st out limit reserve expression environment result events ∧
        RuntimeEvalObservedGoal st out limit reserve expression environment result events)
    (motive_2 := fun st arguments environment out result events reserve _ =>
      RuntimeEvlisFirstReturnGoal st out limit reserve arguments environment result events ∧
        RuntimeEvlisObservedGoal st out limit reserve arguments environment result events)
    (motive_3 := fun st clauses environment out result events reserve _ =>
      RuntimeEvconFirstReturnGoal st out limit reserve clauses environment result events ∧
        RuntimeEvconObservedGoal st out limit reserve clauses environment result events)
    (motive_4 := fun st function arguments environment out result events reserve _ =>
      RuntimeApplyFirstReturnGoal st out limit reserve function arguments environment result events ∧
        RuntimeApplyObservedGoal st out limit reserve function arguments environment result events)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ budget
  runtime_resource_first_return_branches (readerFirmware,printFirmware,readerBackward)

/-- Complete Evlis evaluator recursion for finite semantic resource budgets:
real first-return existence and universal actual-return correctness share the
exact entry reserve. All evaluator recursive IHs are discharged by the real
mutual recursor. The general reader backward theorem remains explicit and
unproved; firmware assumptions and initial resource/invariant contracts remain
visible. This conditional draft does not seal full reader/GC/binary refinement. -/
theorem runtime_evlis_resource_first_return_refines
    (readerFirmware : ReaderFirmwareEnvironment) (printFirmware : PrintObservedFirmwareEnvironment)
    {policy : StackPolicy} {limit : Nat} (readerBackward : ReaderUniformObservedRefinement limit)
    {st out : RuntimeEvalState} {arguments environment result : Ptr}
    {events : List BiosEvent} {reserve : Nat}
    (budget : RuntimeEvlisResourceBudget policy limit st arguments environment out result events reserve) :
    RuntimeEvlisFirstReturnGoal st out limit reserve arguments environment result events ∧
      RuntimeEvlisObservedGoal st out limit reserve arguments environment result events := by
  refine RuntimeEvlisResourceBudget.rec
    (motive_1 := fun st expression environment out result events reserve _ =>
      RuntimeEvalFirstReturnGoal st out limit reserve expression environment result events ∧
        RuntimeEvalObservedGoal st out limit reserve expression environment result events)
    (motive_2 := fun st arguments environment out result events reserve _ =>
      RuntimeEvlisFirstReturnGoal st out limit reserve arguments environment result events ∧
        RuntimeEvlisObservedGoal st out limit reserve arguments environment result events)
    (motive_3 := fun st clauses environment out result events reserve _ =>
      RuntimeEvconFirstReturnGoal st out limit reserve clauses environment result events ∧
        RuntimeEvconObservedGoal st out limit reserve clauses environment result events)
    (motive_4 := fun st function arguments environment out result events reserve _ =>
      RuntimeApplyFirstReturnGoal st out limit reserve function arguments environment result events ∧
        RuntimeApplyObservedGoal st out limit reserve function arguments environment result events)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ budget
  runtime_resource_first_return_branches (readerFirmware,printFirmware,readerBackward)

/-- Complete Evcon evaluator recursion for finite semantic resource budgets:
real first-return existence and universal actual-return correctness share the
exact entry reserve. All evaluator recursive IHs are discharged by the real
mutual recursor. The general reader backward theorem remains explicit and
unproved; firmware assumptions and initial resource/invariant contracts remain
visible. This conditional draft does not seal full reader/GC/binary refinement. -/
theorem runtime_evcon_resource_first_return_refines
    (readerFirmware : ReaderFirmwareEnvironment) (printFirmware : PrintObservedFirmwareEnvironment)
    {policy : StackPolicy} {limit : Nat} (readerBackward : ReaderUniformObservedRefinement limit)
    {st out : RuntimeEvalState} {clauses environment result : Ptr}
    {events : List BiosEvent} {reserve : Nat}
    (budget : RuntimeEvconResourceBudget policy limit st clauses environment out result events reserve) :
    RuntimeEvconFirstReturnGoal st out limit reserve clauses environment result events ∧
      RuntimeEvconObservedGoal st out limit reserve clauses environment result events := by
  refine RuntimeEvconResourceBudget.rec
    (motive_1 := fun st expression environment out result events reserve _ =>
      RuntimeEvalFirstReturnGoal st out limit reserve expression environment result events ∧
        RuntimeEvalObservedGoal st out limit reserve expression environment result events)
    (motive_2 := fun st arguments environment out result events reserve _ =>
      RuntimeEvlisFirstReturnGoal st out limit reserve arguments environment result events ∧
        RuntimeEvlisObservedGoal st out limit reserve arguments environment result events)
    (motive_3 := fun st clauses environment out result events reserve _ =>
      RuntimeEvconFirstReturnGoal st out limit reserve clauses environment result events ∧
        RuntimeEvconObservedGoal st out limit reserve clauses environment result events)
    (motive_4 := fun st function arguments environment out result events reserve _ =>
      RuntimeApplyFirstReturnGoal st out limit reserve function arguments environment result events ∧
        RuntimeApplyObservedGoal st out limit reserve function arguments environment result events)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ budget
  runtime_resource_first_return_branches (readerFirmware,printFirmware,readerBackward)

/-- Complete Apply evaluator recursion for finite semantic resource budgets:
real first-return existence and universal actual-return correctness share the
exact entry reserve. All evaluator recursive IHs are discharged by the real
mutual recursor. The general reader backward theorem remains explicit and
unproved; firmware assumptions and initial resource/invariant contracts remain
visible. This conditional draft does not seal full reader/GC/binary refinement. -/
theorem runtime_apply_resource_first_return_refines
    (readerFirmware : ReaderFirmwareEnvironment) (printFirmware : PrintObservedFirmwareEnvironment)
    {policy : StackPolicy} {limit : Nat} (readerBackward : ReaderUniformObservedRefinement limit)
    {st out : RuntimeEvalState} {function arguments environment result : Ptr}
    {events : List BiosEvent} {reserve : Nat}
    (budget : RuntimeApplyResourceBudget policy limit st function arguments environment out result events reserve) :
    RuntimeApplyFirstReturnGoal st out limit reserve function arguments environment result events ∧
      RuntimeApplyObservedGoal st out limit reserve function arguments environment result events := by
  refine RuntimeApplyResourceBudget.rec
    (motive_1 := fun st expression environment out result events reserve _ =>
      RuntimeEvalFirstReturnGoal st out limit reserve expression environment result events ∧
        RuntimeEvalObservedGoal st out limit reserve expression environment result events)
    (motive_2 := fun st arguments environment out result events reserve _ =>
      RuntimeEvlisFirstReturnGoal st out limit reserve arguments environment result events ∧
        RuntimeEvlisObservedGoal st out limit reserve arguments environment result events)
    (motive_3 := fun st clauses environment out result events reserve _ =>
      RuntimeEvconFirstReturnGoal st out limit reserve clauses environment result events ∧
        RuntimeEvconObservedGoal st out limit reserve clauses environment result events)
    (motive_4 := fun st function arguments environment out result events reserve _ =>
      RuntimeApplyFirstReturnGoal st out limit reserve function arguments environment result events ∧
        RuntimeApplyObservedGoal st out limit reserve function arguments environment result events)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ budget
  runtime_resource_first_return_branches (readerFirmware,printFirmware,readerBackward)

end SectorLisp.X86

#print axioms SectorLisp.X86.runtime_eval_resource_first_return_refines
#print axioms SectorLisp.X86.runtime_evlis_resource_first_return_refines
#print axioms SectorLisp.X86.runtime_evcon_resource_first_return_refines
#print axioms SectorLisp.X86.runtime_apply_resource_first_return_refines
