import SectorLisp.X86.RuntimeResourceBudget
import SectorLisp.X86.RuntimeBudgetResources

namespace SectorLisp.X86

open AssemblyConcrete AssemblyPrinter

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- The existing collection profile supplies the represented finite witness.
Old capacity/depth bounds then provide the same GC fit and capacity conditions
used by the explicit resource annotation, without adding a semantic premise. -/
theorem runtime_gc_bounds_to_fit_capacity {policy : StackPolicy} {semantic : RuntimeEvalState}
    {initialNext outputNext : Nat} {root outputRoot : Ptr} {outputHeap : Heap}
    (profile : AssemblyLisp.CarFirstHeapCollect initialNext semantic.eval.data.heap semantic.eval.data.next
      root outputHeap outputNext outputRoot)
    (bounds : RuntimeGcLocalBounds policy semantic root) :
    GcStackFits policy semantic root ∧
      (∀ tree, Represents semantic.eval.data.heap root tree → semantic.eval.data.next+tree.cells<8192) := by
  obtain ⟨reserve,certificate⟩ := gc_profile_has_stack profile
  obtain ⟨value,represented,reserveEq⟩ := certificate
  refine ⟨⟨reserve,⟨value,represented,reserveEq⟩,?_⟩,?_⟩
  · rw [reserveEq]
    exact (bounds.trees value represented).2
  · intro tree represented
    exact (bounds.trees tree represented).1

/-- A GC fit certificate selects one represented tree. Uniqueness identifies
every represented tree with that witness, retaining the old universal depth
bound; the original universal capacity premise is passed through unchanged. -/
theorem runtime_gc_fit_capacity_to_bounds {policy : StackPolicy} {semantic : RuntimeEvalState} {root : Ptr}
    (fits : GcStackFits policy semantic root)
    (capacity : ∀ tree, Represents semantic.eval.data.heap root tree → semantic.eval.data.next+tree.cells<8192) :
    RuntimeGcLocalBounds policy semantic root := by
  obtain ⟨reserve,certificate,within⟩ := fits
  obtain ⟨selected,represented,reserveEq⟩ := certificate
  refine ⟨?_⟩
  intro tree treeRep
  have same : selected=tree := represents_unique represented treeRep
  subst tree
  refine ⟨capacity selected represented,?_⟩
  rw [←reserveEq]
  exact within

/-- The two GC resource presentations are equivalent in every existing
collection branch. The finite profile is already a premise of that branch;
no stronger capacity, chosen machine state or successful execution is added. -/
theorem runtime_gc_bounds_iff_fit_capacity {policy : StackPolicy} {semantic : RuntimeEvalState}
    {initialNext outputNext : Nat} {root outputRoot : Ptr} {outputHeap : Heap}
    (profile : AssemblyLisp.CarFirstHeapCollect initialNext semantic.eval.data.heap semantic.eval.data.next
      root outputHeap outputNext outputRoot) :
    RuntimeGcLocalBounds policy semantic root ↔
      GcStackFits policy semantic root ∧
        (∀ tree, Represents semantic.eval.data.heap root tree → semantic.eval.data.next+tree.cells<8192) :=
  ⟨fun bounds => runtime_gc_bounds_to_fit_capacity profile bounds,
    fun conditions => runtime_gc_fit_capacity_to_bounds conditions.1 conditions.2⟩

/-- All eighteen old rules convert through their real mutual recursor. Source
fetches, current rereads, events, allocation capacity and READ/PRINT bounds are
retained; only the GC presentation changes using its existing profile. -/
macro "runtime_budget_to_resource_branches" : tactic => `(tactic| (
  next =>
    intro st environment
    exact RuntimeEvalResourceBudget.nil st environment
  next =>
    intro st symbol environment result nonNil lookup
    exact RuntimeEvalResourceBudget.symbol nonNil lookup
  next =>
    intro st address arguments environment value rest expressionCell argumentCell
    exact RuntimeEvalResourceBudget.quoted expressionCell argumentCell
  next =>
    intro st out address clauses environment result events reserve expressionCell conditional conditionalIH
    exact RuntimeEvalResourceBudget.conditional expressionCell conditionalIH
  next =>
    intro st st1 st2 address function arguments environment values result firstEvents secondEvents heap next root evlisReserve applyReserve
      expressionCell notQuote notCond sequenced applied collected gcBounds sequencedIH appliedIH
    have converted := runtime_gc_bounds_to_fit_capacity collected gcBounds
    exact RuntimeEvalResourceBudget.application expressionCell notQuote notCond sequencedIH appliedIH
      collected converted.1 converted.2
  next =>
    intro st environment
    exact RuntimeEvlisResourceBudget.nil st environment
  next =>
    intro st st1 st2 arguments expression savedTail environment value values firstEvents secondEvents headReserve tailReserve
      nonNil fields evaluated remaining capacity evaluatedIH remainingIH
    exact RuntimeEvlisResourceBudget.cons nonNil fields evaluatedIH remainingIH capacity
  next =>
    intro st st1 st2 clauses clause rest test payload environment predicate currentClause currentRest ignored
      bodyTail body bodyRest result firstEvents secondEvents predicateReserve bodyReserve clausesCell testCell tested positive
      currentCell currentFields bodyFields chosen testedIH chosenIH
    exact RuntimeEvconResourceBudget.selected clausesCell testCell testedIH positive currentCell currentFields bodyFields chosenIH
  next =>
    intro st st1 st2 clauses clause rest test payload environment ignored tail result firstEvents secondEvents predicateReserve bodyReserve
      clausesCell testCell tested currentCell remaining testedIH remainingIH
    exact RuntimeEvconResourceBudget.skipped clausesCell testCell testedIH currentCell remainingIH
  next =>
    intro st data out address arguments environment tag functionTail parameters savedBodyTail ignored bodyTail body rest
      extended result events bodyReserve functionCell parameterCell paired currentTail currentBody evaluated capacity evaluatedIH
    exact RuntimeApplyResourceBudget.anonymous functionCell parameterCell paired currentTail currentBody evaluatedIH capacity
  next =>
    intro st out symbol arguments environment function result events applyReserve kind lookup applied appliedIH
    exact RuntimeApplyResourceBudget.resolve kind lookup appliedIH
  next =>
    intro st symbol arguments environment p tail q rest kind fields tailFields
    exact RuntimeApplyResourceBudget.eq kind fields tailFields
  next =>
    intro st symbol arguments environment p tail q rest kind fields tailFields capacity
    exact RuntimeApplyResourceBudget.cons kind fields tailFields capacity
  next =>
    intro st symbol arguments environment p rest kind fields
    exact RuntimeApplyResourceBudget.atom kind fields
  next =>
    intro st symbol arguments environment p rest x y kind fields objectFields
    exact RuntimeApplyResourceBudget.car kind fields objectFields
  next =>
    intro st symbol arguments environment p rest x y kind fields objectFields
    exact RuntimeApplyResourceBudget.cdr kind fields objectFields
  next =>
    intro st out symbol arguments environment p rest result events kind fields fits bounds
    exact RuntimeApplyResourceBudget.read kind fields fits bounds
  next =>
    intro st out symbol arguments environment p rest result events kind fields fits
    exact RuntimeApplyResourceBudget.print kind fields fits
))

/-- The reverse eighteen handlers preserve every original resource and exact
reserve, using uniqueness only to restore the old GC universal depth bound. -/
macro "runtime_resource_budget_to_existing_branches" : tactic => `(tactic| (
  next =>
    intro st environment
    exact RuntimeEvalBudget.nil st environment
  next =>
    intro st symbol environment result nonNil lookup
    exact RuntimeEvalBudget.symbol nonNil lookup
  next =>
    intro st address arguments environment value rest expressionCell argumentCell
    exact RuntimeEvalBudget.quoted expressionCell argumentCell
  next =>
    intro st out address clauses environment result events reserve expressionCell conditional conditionalIH
    exact RuntimeEvalBudget.conditional expressionCell conditionalIH
  next =>
    intro st st1 st2 address function arguments environment values result firstEvents secondEvents heap next root evlisReserve applyReserve
      expressionCell notQuote notCond sequenced applied collected gcFit capacity sequencedIH appliedIH
    have converted := runtime_gc_fit_capacity_to_bounds gcFit capacity
    exact RuntimeEvalBudget.application expressionCell notQuote notCond sequencedIH appliedIH
      collected converted
  next =>
    intro st environment
    exact RuntimeEvlisBudget.nil st environment
  next =>
    intro st st1 st2 arguments expression savedTail environment value values firstEvents secondEvents headReserve tailReserve
      nonNil fields evaluated remaining capacity evaluatedIH remainingIH
    exact RuntimeEvlisBudget.cons nonNil fields evaluatedIH remainingIH capacity
  next =>
    intro st st1 st2 clauses clause rest test payload environment predicate currentClause currentRest ignored
      bodyTail body bodyRest result firstEvents secondEvents predicateReserve bodyReserve clausesCell testCell tested positive
      currentCell currentFields bodyFields chosen testedIH chosenIH
    exact RuntimeEvconBudget.selected clausesCell testCell testedIH positive currentCell currentFields bodyFields chosenIH
  next =>
    intro st st1 st2 clauses clause rest test payload environment ignored tail result firstEvents secondEvents predicateReserve bodyReserve
      clausesCell testCell tested currentCell remaining testedIH remainingIH
    exact RuntimeEvconBudget.skipped clausesCell testCell testedIH currentCell remainingIH
  next =>
    intro st data out address arguments environment tag functionTail parameters savedBodyTail ignored bodyTail body rest
      extended result events bodyReserve functionCell parameterCell paired currentTail currentBody evaluated capacity evaluatedIH
    exact RuntimeApplyBudget.anonymous functionCell parameterCell paired currentTail currentBody evaluatedIH capacity
  next =>
    intro st out symbol arguments environment function result events applyReserve kind lookup applied appliedIH
    exact RuntimeApplyBudget.resolve kind lookup appliedIH
  next =>
    intro st symbol arguments environment p tail q rest kind fields tailFields
    exact RuntimeApplyBudget.eq kind fields tailFields
  next =>
    intro st symbol arguments environment p tail q rest kind fields tailFields capacity
    exact RuntimeApplyBudget.cons kind fields tailFields capacity
  next =>
    intro st symbol arguments environment p rest kind fields
    exact RuntimeApplyBudget.atom kind fields
  next =>
    intro st symbol arguments environment p rest x y kind fields objectFields
    exact RuntimeApplyBudget.car kind fields objectFields
  next =>
    intro st symbol arguments environment p rest x y kind fields objectFields
    exact RuntimeApplyBudget.cdr kind fields objectFields
  next =>
    intro st out symbol arguments environment p rest result events kind fields fits bounds
    exact RuntimeApplyBudget.read kind fields fits bounds
  next =>
    intro st out symbol arguments environment p rest result events kind fields fits
    exact RuntimeApplyBudget.print kind fields fits
))

/-- Convert Eval at the same policy, limit, semantic states, pointers,
result, ordered events and exact reserve. No additional premise is required. -/
theorem runtime_eval_budget_to_resource {policy : StackPolicy} {limit : Nat}
    {st out : RuntimeEvalState} {expression environment result : Ptr} {events : List BiosEvent} {reserve : Nat}
    (budget : RuntimeEvalBudget policy limit st expression environment out result events reserve) :
    RuntimeEvalResourceBudget policy limit st expression environment out result events reserve := by
  refine RuntimeEvalBudget.rec
    (motive_1 := fun st expression environment out result events reserve _ =>
      RuntimeEvalResourceBudget policy limit st expression environment out result events reserve)
    (motive_2 := fun st arguments environment out result events reserve _ =>
      RuntimeEvlisResourceBudget policy limit st arguments environment out result events reserve)
    (motive_3 := fun st clauses environment out result events reserve _ =>
      RuntimeEvconResourceBudget policy limit st clauses environment out result events reserve)
    (motive_4 := fun st function arguments environment out result events reserve _ =>
      RuntimeApplyResourceBudget policy limit st function arguments environment out result events reserve)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ budget
  runtime_budget_to_resource_branches

/-- Convert Evlis at the same policy, limit, semantic states, pointers,
result, ordered events and exact reserve. No additional premise is required. -/
theorem runtime_evlis_budget_to_resource {policy : StackPolicy} {limit : Nat}
    {st out : RuntimeEvalState} {arguments environment result : Ptr} {events : List BiosEvent} {reserve : Nat}
    (budget : RuntimeEvlisBudget policy limit st arguments environment out result events reserve) :
    RuntimeEvlisResourceBudget policy limit st arguments environment out result events reserve := by
  refine RuntimeEvlisBudget.rec
    (motive_1 := fun st expression environment out result events reserve _ =>
      RuntimeEvalResourceBudget policy limit st expression environment out result events reserve)
    (motive_2 := fun st arguments environment out result events reserve _ =>
      RuntimeEvlisResourceBudget policy limit st arguments environment out result events reserve)
    (motive_3 := fun st clauses environment out result events reserve _ =>
      RuntimeEvconResourceBudget policy limit st clauses environment out result events reserve)
    (motive_4 := fun st function arguments environment out result events reserve _ =>
      RuntimeApplyResourceBudget policy limit st function arguments environment out result events reserve)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ budget
  runtime_budget_to_resource_branches

/-- Convert Evcon at the same policy, limit, semantic states, pointers,
result, ordered events and exact reserve. No additional premise is required. -/
theorem runtime_evcon_budget_to_resource {policy : StackPolicy} {limit : Nat}
    {st out : RuntimeEvalState} {clauses environment result : Ptr} {events : List BiosEvent} {reserve : Nat}
    (budget : RuntimeEvconBudget policy limit st clauses environment out result events reserve) :
    RuntimeEvconResourceBudget policy limit st clauses environment out result events reserve := by
  refine RuntimeEvconBudget.rec
    (motive_1 := fun st expression environment out result events reserve _ =>
      RuntimeEvalResourceBudget policy limit st expression environment out result events reserve)
    (motive_2 := fun st arguments environment out result events reserve _ =>
      RuntimeEvlisResourceBudget policy limit st arguments environment out result events reserve)
    (motive_3 := fun st clauses environment out result events reserve _ =>
      RuntimeEvconResourceBudget policy limit st clauses environment out result events reserve)
    (motive_4 := fun st function arguments environment out result events reserve _ =>
      RuntimeApplyResourceBudget policy limit st function arguments environment out result events reserve)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ budget
  runtime_budget_to_resource_branches

/-- Convert Apply at the same policy, limit, semantic states, pointers,
result, ordered events and exact reserve. No additional premise is required. -/
theorem runtime_apply_budget_to_resource {policy : StackPolicy} {limit : Nat}
    {st out : RuntimeEvalState} {function arguments environment result : Ptr} {events : List BiosEvent} {reserve : Nat}
    (budget : RuntimeApplyBudget policy limit st function arguments environment out result events reserve) :
    RuntimeApplyResourceBudget policy limit st function arguments environment out result events reserve := by
  refine RuntimeApplyBudget.rec
    (motive_1 := fun st expression environment out result events reserve _ =>
      RuntimeEvalResourceBudget policy limit st expression environment out result events reserve)
    (motive_2 := fun st arguments environment out result events reserve _ =>
      RuntimeEvlisResourceBudget policy limit st arguments environment out result events reserve)
    (motive_3 := fun st clauses environment out result events reserve _ =>
      RuntimeEvconResourceBudget policy limit st clauses environment out result events reserve)
    (motive_4 := fun st function arguments environment out result events reserve _ =>
      RuntimeApplyResourceBudget policy limit st function arguments environment out result events reserve)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ budget
  runtime_budget_to_resource_branches

/-- Convert Eval at the same policy, limit, semantic states, pointers,
result, ordered events and exact reserve. No additional premise is required. -/
theorem runtime_eval_resource_budget_to_existing {policy : StackPolicy} {limit : Nat}
    {st out : RuntimeEvalState} {expression environment result : Ptr} {events : List BiosEvent} {reserve : Nat}
    (budget : RuntimeEvalResourceBudget policy limit st expression environment out result events reserve) :
    RuntimeEvalBudget policy limit st expression environment out result events reserve := by
  refine RuntimeEvalResourceBudget.rec
    (motive_1 := fun st expression environment out result events reserve _ =>
      RuntimeEvalBudget policy limit st expression environment out result events reserve)
    (motive_2 := fun st arguments environment out result events reserve _ =>
      RuntimeEvlisBudget policy limit st arguments environment out result events reserve)
    (motive_3 := fun st clauses environment out result events reserve _ =>
      RuntimeEvconBudget policy limit st clauses environment out result events reserve)
    (motive_4 := fun st function arguments environment out result events reserve _ =>
      RuntimeApplyBudget policy limit st function arguments environment out result events reserve)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ budget
  runtime_resource_budget_to_existing_branches

/-- Convert Evlis at the same policy, limit, semantic states, pointers,
result, ordered events and exact reserve. No additional premise is required. -/
theorem runtime_evlis_resource_budget_to_existing {policy : StackPolicy} {limit : Nat}
    {st out : RuntimeEvalState} {arguments environment result : Ptr} {events : List BiosEvent} {reserve : Nat}
    (budget : RuntimeEvlisResourceBudget policy limit st arguments environment out result events reserve) :
    RuntimeEvlisBudget policy limit st arguments environment out result events reserve := by
  refine RuntimeEvlisResourceBudget.rec
    (motive_1 := fun st expression environment out result events reserve _ =>
      RuntimeEvalBudget policy limit st expression environment out result events reserve)
    (motive_2 := fun st arguments environment out result events reserve _ =>
      RuntimeEvlisBudget policy limit st arguments environment out result events reserve)
    (motive_3 := fun st clauses environment out result events reserve _ =>
      RuntimeEvconBudget policy limit st clauses environment out result events reserve)
    (motive_4 := fun st function arguments environment out result events reserve _ =>
      RuntimeApplyBudget policy limit st function arguments environment out result events reserve)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ budget
  runtime_resource_budget_to_existing_branches

/-- Convert Evcon at the same policy, limit, semantic states, pointers,
result, ordered events and exact reserve. No additional premise is required. -/
theorem runtime_evcon_resource_budget_to_existing {policy : StackPolicy} {limit : Nat}
    {st out : RuntimeEvalState} {clauses environment result : Ptr} {events : List BiosEvent} {reserve : Nat}
    (budget : RuntimeEvconResourceBudget policy limit st clauses environment out result events reserve) :
    RuntimeEvconBudget policy limit st clauses environment out result events reserve := by
  refine RuntimeEvconResourceBudget.rec
    (motive_1 := fun st expression environment out result events reserve _ =>
      RuntimeEvalBudget policy limit st expression environment out result events reserve)
    (motive_2 := fun st arguments environment out result events reserve _ =>
      RuntimeEvlisBudget policy limit st arguments environment out result events reserve)
    (motive_3 := fun st clauses environment out result events reserve _ =>
      RuntimeEvconBudget policy limit st clauses environment out result events reserve)
    (motive_4 := fun st function arguments environment out result events reserve _ =>
      RuntimeApplyBudget policy limit st function arguments environment out result events reserve)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ budget
  runtime_resource_budget_to_existing_branches

/-- Convert Apply at the same policy, limit, semantic states, pointers,
result, ordered events and exact reserve. No additional premise is required. -/
theorem runtime_apply_resource_budget_to_existing {policy : StackPolicy} {limit : Nat}
    {st out : RuntimeEvalState} {function arguments environment result : Ptr} {events : List BiosEvent} {reserve : Nat}
    (budget : RuntimeApplyResourceBudget policy limit st function arguments environment out result events reserve) :
    RuntimeApplyBudget policy limit st function arguments environment out result events reserve := by
  refine RuntimeApplyResourceBudget.rec
    (motive_1 := fun st expression environment out result events reserve _ =>
      RuntimeEvalBudget policy limit st expression environment out result events reserve)
    (motive_2 := fun st arguments environment out result events reserve _ =>
      RuntimeEvlisBudget policy limit st arguments environment out result events reserve)
    (motive_3 := fun st clauses environment out result events reserve _ =>
      RuntimeEvconBudget policy limit st clauses environment out result events reserve)
    (motive_4 := fun st function arguments environment out result events reserve _ =>
      RuntimeApplyBudget policy limit st function arguments environment out result events reserve)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ budget
  runtime_resource_budget_to_existing_branches

/-- Both resource presentations describe the same finite Eval derivations.
This semantic equivalence does not assert any machine execution or whole
reader/evaluator/GC/fixed-binary refinement. -/
theorem runtime_eval_budget_iff_resource {policy : StackPolicy} {limit : Nat}
    {st out : RuntimeEvalState} {expression environment result : Ptr} {events : List BiosEvent} {reserve : Nat} :
    RuntimeEvalBudget policy limit st expression environment out result events reserve ↔
      RuntimeEvalResourceBudget policy limit st expression environment out result events reserve :=
  ⟨runtime_eval_budget_to_resource,runtime_eval_resource_budget_to_existing⟩

/-- Both resource presentations describe the same finite Evlis derivations.
This semantic equivalence does not assert any machine execution or whole
reader/evaluator/GC/fixed-binary refinement. -/
theorem runtime_evlis_budget_iff_resource {policy : StackPolicy} {limit : Nat}
    {st out : RuntimeEvalState} {arguments environment result : Ptr} {events : List BiosEvent} {reserve : Nat} :
    RuntimeEvlisBudget policy limit st arguments environment out result events reserve ↔
      RuntimeEvlisResourceBudget policy limit st arguments environment out result events reserve :=
  ⟨runtime_evlis_budget_to_resource,runtime_evlis_resource_budget_to_existing⟩

/-- Both resource presentations describe the same finite Evcon derivations.
This semantic equivalence does not assert any machine execution or whole
reader/evaluator/GC/fixed-binary refinement. -/
theorem runtime_evcon_budget_iff_resource {policy : StackPolicy} {limit : Nat}
    {st out : RuntimeEvalState} {clauses environment result : Ptr} {events : List BiosEvent} {reserve : Nat} :
    RuntimeEvconBudget policy limit st clauses environment out result events reserve ↔
      RuntimeEvconResourceBudget policy limit st clauses environment out result events reserve :=
  ⟨runtime_evcon_budget_to_resource,runtime_evcon_resource_budget_to_existing⟩

/-- Both resource presentations describe the same finite Apply derivations.
This semantic equivalence does not assert any machine execution or whole
reader/evaluator/GC/fixed-binary refinement. -/
theorem runtime_apply_budget_iff_resource {policy : StackPolicy} {limit : Nat}
    {st out : RuntimeEvalState} {function arguments environment result : Ptr} {events : List BiosEvent} {reserve : Nat} :
    RuntimeApplyBudget policy limit st function arguments environment out result events reserve ↔
      RuntimeApplyResourceBudget policy limit st function arguments environment out result events reserve :=
  ⟨runtime_apply_budget_to_resource,runtime_apply_resource_budget_to_existing⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.runtime_gc_bounds_to_fit_capacity
#print axioms SectorLisp.X86.runtime_gc_fit_capacity_to_bounds
#print axioms SectorLisp.X86.runtime_gc_bounds_iff_fit_capacity
#print axioms SectorLisp.X86.runtime_eval_budget_to_resource
#print axioms SectorLisp.X86.runtime_evlis_budget_to_resource
#print axioms SectorLisp.X86.runtime_evcon_budget_to_resource
#print axioms SectorLisp.X86.runtime_apply_budget_to_resource
#print axioms SectorLisp.X86.runtime_eval_resource_budget_to_existing
#print axioms SectorLisp.X86.runtime_evlis_resource_budget_to_existing
#print axioms SectorLisp.X86.runtime_evcon_resource_budget_to_existing
#print axioms SectorLisp.X86.runtime_apply_resource_budget_to_existing
#print axioms SectorLisp.X86.runtime_eval_budget_iff_resource
#print axioms SectorLisp.X86.runtime_evlis_budget_iff_resource
#print axioms SectorLisp.X86.runtime_evcon_budget_iff_resource
#print axioms SectorLisp.X86.runtime_apply_budget_iff_resource
