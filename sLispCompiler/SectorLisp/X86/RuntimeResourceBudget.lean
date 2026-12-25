import SectorLisp.AssemblyConcretePrimitiveStack
import SectorLisp.AssemblyConcreteGcStack
import SectorLisp.AssemblyConcreteStackProjection
import SectorLisp.X86.ReaderMachineEnvironment
import SectorLisp.X86.RuntimeBudgetResources

namespace SectorLisp.X86

open AssemblyConcrete AssemblyPrinter

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/- Strengthened semantic resource annotation for the eighteen-case mutual
machine proof, retaining the original finite rules and the existing allocation
and READ/PRINT resource duties. Every source fetch, current heap reread,
collection relation, event order and reserve formula is retained. GC adequacy
is explicit GcStackFits plus capacity for every represented result tree.
These duties contain no machine state, chosen endpoint, execution count,
desired postcondition or branch correctness hypothesis.

READ retains both ReadStackFits and the existing pure RuntimeReadLocalBounds
for the final heap, common limit and scratch interval. The existing
runtime_read_local_resources_of_bounds and runtime_call_reader_whole_resources
combine those bounds with the initial invariant and actual uniform room to
supply ReaderWholeResources. Machine correctness, firmware availability and
preservation, and actual initial RAM representation remain separate. -/
mutual
  /-- Structural semantics of the fixed assembly. Only the ordinary
  application path performs the outer collection. NIL is a direct return;
  COND is a tail transfer and does not insert the C profile's extra GC. -/
  inductive RuntimeEvalResourceBudget (policy : StackPolicy) (limit : Nat) :
      RuntimeEvalState → Ptr → Ptr → RuntimeEvalState → Ptr → List X86.BiosEvent → Nat → Prop where
    | nil (st environment) : RuntimeEvalResourceBudget policy limit st (.atom 0) environment st (.atom 0) [] 16
    | symbol {st symbol environment result} : symbol ≠ 0 →
        AssemblyLisp.Assoc st.eval.data.heap (.atom symbol) environment result →
        RuntimeEvalResourceBudget policy limit st (.atom symbol) environment st result [] 16
    | quoted {st address arguments environment value rest} :
        AssemblyLisp.fetch st.eval (.cell address) = some (.atom 12,arguments) →
        AssemblyLisp.fetch st.eval arguments = some (value,rest) →
        RuntimeEvalResourceBudget policy limit st (.cell address) environment st value [] 16
    | conditional {st out address clauses environment result events reserve} :
        AssemblyLisp.fetch st.eval (.cell address) = some (.atom 18,clauses) →
        RuntimeEvconResourceBudget policy limit st clauses environment out result events reserve →
        RuntimeEvalResourceBudget policy limit st (.cell address) environment out result events (max 16 reserve)
    | application {st st1 st2 address function arguments environment values result
        firstEvents secondEvents heap next root evlisReserve applyReserve} :
        AssemblyLisp.fetch st.eval (.cell address) = some (function,arguments) →
        function ≠ .atom 12 → function ≠ .atom 18 →
        RuntimeEvlisResourceBudget policy limit st arguments environment st1 values firstEvents evlisReserve →
        RuntimeApplyResourceBudget policy limit st1 function values environment st2 result secondEvents applyReserve →
        AssemblyLisp.CarFirstHeapCollect st.eval.data.next st2.eval.data.heap st2.eval.data.next result heap next root →
        GcStackFits policy st2 result →
        (∀ tree, Represents st2.eval.data.heap result tree → st2.eval.data.next+tree.cells<8192) →
        RuntimeEvalResourceBudget policy limit st (.cell address) environment (runtimeCollect st2 heap next) root
          (firstEvents++secondEvents)
          (applicationStackReserve policy st2 result evlisReserve applyReserve)

  /-- The original argument tail is saved before Eval and reused afterwards;
  this relation does not refetch that tail from the post-Eval heap. -/
  inductive RuntimeEvlisResourceBudget (policy : StackPolicy) (limit : Nat) :
      RuntimeEvalState → Ptr → Ptr → RuntimeEvalState → Ptr → List X86.BiosEvent → Nat → Prop where
    | nil (st environment) : RuntimeEvlisResourceBudget policy limit st (.atom 0) environment st (.atom 0) [] 16
    | cons {st st1 st2 arguments expression savedTail environment value values ev1 ev2 headReserve tailReserve} :
        arguments ≠ .atom 0 →
        AssemblyLisp.fetch st.eval arguments = some (expression,savedTail) →
        RuntimeEvalResourceBudget policy limit st expression environment st1 value ev1 headReserve →
        RuntimeEvlisResourceBudget policy limit st1 savedTail environment st2 values ev2 tailReserve →
        st2.eval.data.next+1<8192 →
        RuntimeEvlisResourceBudget policy limit st arguments environment (runtimeAlloc st2 value values)
          (.cell st2.eval.data.next) (ev1++ev2) (evlisStackReserve headReserve tailReserve)

  /-- Evcon saves the clause-list pointer. After predicate Eval, both the
  selected clause pointer and skipped tail are actual reads of the current
  heap. The selected body is then evaluated by a tail transfer. -/
  inductive RuntimeEvconResourceBudget (policy : StackPolicy) (limit : Nat) :
      RuntimeEvalState → Ptr → Ptr → RuntimeEvalState → Ptr → List X86.BiosEvent → Nat → Prop where
    | selected {st st1 st2 clauses clause rest test payload environment predicate
        currentClause currentRest ignored bodyTail body bodyRest result ev1 ev2 predicateReserve bodyReserve} :
        AssemblyLisp.fetch st.eval clauses = some (clause,rest) → AssemblyLisp.fetch st.eval clause = some (test,payload) →
        RuntimeEvalResourceBudget policy limit st test environment st1 predicate ev1 predicateReserve → predicate ≠ .atom 0 →
        AssemblyLisp.fetch st1.eval clauses = some (currentClause,currentRest) →
        AssemblyLisp.fetch st1.eval currentClause = some (ignored,bodyTail) →
        AssemblyLisp.fetch st1.eval bodyTail = some (body,bodyRest) →
        RuntimeEvalResourceBudget policy limit st1 body environment st2 result ev2 bodyReserve →
        RuntimeEvconResourceBudget policy limit st clauses environment st2 result (ev1++ev2) (evconStackReserve predicateReserve bodyReserve)
    | skipped {st st1 st2 clauses clause rest test payload environment ignored tail result ev1 ev2 predicateReserve bodyReserve} :
        AssemblyLisp.fetch st.eval clauses = some (clause,rest) → AssemblyLisp.fetch st.eval clause = some (test,payload) →
        RuntimeEvalResourceBudget policy limit st test environment st1 (.atom 0) ev1 predicateReserve →
        AssemblyLisp.fetch st1.eval clauses = some (ignored,tail) →
        RuntimeEvconResourceBudget policy limit st1 tail environment st2 result ev2 bodyReserve →
        RuntimeEvconResourceBudget policy limit st clauses environment st2 result (ev1++ev2) (evconStackReserve predicateReserve bodyReserve)

  inductive RuntimeApplyResourceBudget (policy : StackPolicy) (limit : Nat) :
      RuntimeEvalState → Ptr → Ptr → Ptr → RuntimeEvalState → Ptr → List X86.BiosEvent → Nat → Prop where
    | anonymous {st st1 st2 address arguments environment tag functionTail parameters savedBodyTail
        ignored bodyTail body rest extended result events bodyReserve} :
        AssemblyLisp.fetch st.eval (.cell address) = some (tag,functionTail) →
        AssemblyLisp.fetch st.eval functionTail = some (parameters,savedBodyTail) →
        AssemblyLisp.Pairlis st.eval.data parameters arguments environment st1 extended →
        AssemblyLisp.fetch (runtimePairlis st st1).eval functionTail = some (ignored,bodyTail) →
        AssemblyLisp.fetch (runtimePairlis st st1).eval bodyTail = some (body,rest) →
        RuntimeEvalResourceBudget policy limit (runtimePairlis st st1) body extended st2 result events bodyReserve →
        st1.next<8192 →
        RuntimeApplyResourceBudget policy limit st (.cell address) arguments environment st2 result events (max 16 bodyReserve)
    | resolve {st out symbol arguments environment function result events applyReserve} :
        AssemblyLisp.builtinKind symbol = .resolve → AssemblyLisp.Assoc st.eval.data.heap (.atom symbol) environment function →
        RuntimeApplyResourceBudget policy limit st function arguments environment out result events applyReserve →
        RuntimeApplyResourceBudget policy limit st (.atom symbol) arguments environment out result events (max 16 applyReserve)
    | eq {st symbol arguments environment p tail q rest} : AssemblyLisp.builtinKind symbol = .eq →
        AssemblyLisp.fetch st.eval arguments = some (p,tail) → AssemblyLisp.fetch st.eval tail = some (q,rest) →
        RuntimeApplyResourceBudget policy limit st (.atom symbol) arguments environment st (AssemblyLisp.eqResult p q) [] 16
    | cons {st symbol arguments environment p tail q rest} : AssemblyLisp.builtinKind symbol = .cons →
        AssemblyLisp.fetch st.eval arguments = some (p,tail) → AssemblyLisp.fetch st.eval tail = some (q,rest) →
        st.eval.data.next+1<8192 →
        RuntimeApplyResourceBudget policy limit st (.atom symbol) arguments environment (runtimeAlloc st p q) (.cell st.eval.data.next) [] 16
    | atom {st symbol arguments environment p rest} : AssemblyLisp.builtinKind symbol = .atom →
        AssemblyLisp.fetch st.eval arguments = some (p,rest) →
        RuntimeApplyResourceBudget policy limit st (.atom symbol) arguments environment st (AssemblyLisp.atomResult p) [] 16
    | car {st symbol arguments environment p rest x y} : AssemblyLisp.builtinKind symbol = .car →
        AssemblyLisp.fetch st.eval arguments = some (p,rest) → AssemblyLisp.fetch st.eval p = some (x,y) →
        RuntimeApplyResourceBudget policy limit st (.atom symbol) arguments environment st x [] 16
    | cdr {st symbol arguments environment p rest x y} : AssemblyLisp.builtinKind symbol = .cdr →
        AssemblyLisp.fetch st.eval arguments = some (p,rest) → AssemblyLisp.fetch st.eval p = some (x,y) →
        RuntimeApplyResourceBudget policy limit st (.atom symbol) arguments environment st y [] 16
    | read {st out symbol arguments environment p rest result events} :
        AssemblyLisp.builtinKind symbol = .read → AssemblyLisp.fetch st.eval arguments = some (p,rest) →
        ReadStackFits policy readerMachineContext st arguments p environment out result events →
        RuntimeReadLocalBounds st out limit →
        RuntimeApplyResourceBudget policy limit st (.atom symbol) arguments environment out result events (max 16 (policy.readReserve st arguments))
    | print {st out symbol arguments environment p rest result events} :
        AssemblyLisp.builtinKind symbol = .print → AssemblyLisp.fetch st.eval arguments = some (p,rest) →
        PrintStackFits policy ⟨0,2⟩ st arguments p environment out result events →
        RuntimeApplyResourceBudget policy limit st (.atom symbol) arguments environment out result events (max 16 (policy.printReserve st arguments))
end

/-- All18 resource rules preserve the original stack-budget semantics.
Local allocation/GC fit/capacity conditions are erased; real finite READ/PRINT
certificates supply the corresponding original semantic effects. No execution
or satisfaction of an arbitrary policy is asserted by this erasure proof. -/
macro "runtime_resource_budget_erasure_branches" : tactic => `(tactic| (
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
      expressionCell notQuote notCond sequenced applied collected gcFit capacity sequencedIH appliedIH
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
theorem runtime_eval_resource_budget_erases {policy : StackPolicy} {limit : Nat}
    {st out : RuntimeEvalState} {expression environment result : Ptr} {events : List BiosEvent} {reserve : Nat}
    (budget : RuntimeEvalResourceBudget policy limit st expression environment out result events reserve) :
    EvalStackBudget policy readerMachineContext ⟨0,2⟩ st expression environment out result events reserve := by
  refine RuntimeEvalResourceBudget.rec
    (motive_1 := fun st expression environment out result events reserve _ =>
      EvalStackBudget policy readerMachineContext ⟨0,2⟩ st expression environment out result events reserve)
    (motive_2 := fun st arguments environment out result events reserve _ =>
      EvlisStackBudget policy readerMachineContext ⟨0,2⟩ st arguments environment out result events reserve)
    (motive_3 := fun st clauses environment out result events reserve _ =>
      EvconStackBudget policy readerMachineContext ⟨0,2⟩ st clauses environment out result events reserve)
    (motive_4 := fun st function arguments environment out result events reserve _ =>
      ApplyStackBudget policy readerMachineContext ⟨0,2⟩ st function arguments environment out result events reserve)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ budget
  runtime_resource_budget_erasure_branches

/-- Resource-annotated Evlis retains the exact original reserve and states. -/
theorem runtime_evlis_resource_budget_erases {policy : StackPolicy} {limit : Nat}
    {st out : RuntimeEvalState} {arguments environment result : Ptr} {events : List BiosEvent} {reserve : Nat}
    (budget : RuntimeEvlisResourceBudget policy limit st arguments environment out result events reserve) :
    EvlisStackBudget policy readerMachineContext ⟨0,2⟩ st arguments environment out result events reserve := by
  refine RuntimeEvlisResourceBudget.rec
    (motive_1 := fun st expression environment out result events reserve _ =>
      EvalStackBudget policy readerMachineContext ⟨0,2⟩ st expression environment out result events reserve)
    (motive_2 := fun st arguments environment out result events reserve _ =>
      EvlisStackBudget policy readerMachineContext ⟨0,2⟩ st arguments environment out result events reserve)
    (motive_3 := fun st clauses environment out result events reserve _ =>
      EvconStackBudget policy readerMachineContext ⟨0,2⟩ st clauses environment out result events reserve)
    (motive_4 := fun st function arguments environment out result events reserve _ =>
      ApplyStackBudget policy readerMachineContext ⟨0,2⟩ st function arguments environment out result events reserve)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ budget
  runtime_resource_budget_erasure_branches

/-- Resource-annotated Evcon retains the exact original reserve and states. -/
theorem runtime_evcon_resource_budget_erases {policy : StackPolicy} {limit : Nat}
    {st out : RuntimeEvalState} {clauses environment result : Ptr} {events : List BiosEvent} {reserve : Nat}
    (budget : RuntimeEvconResourceBudget policy limit st clauses environment out result events reserve) :
    EvconStackBudget policy readerMachineContext ⟨0,2⟩ st clauses environment out result events reserve := by
  refine RuntimeEvconResourceBudget.rec
    (motive_1 := fun st expression environment out result events reserve _ =>
      EvalStackBudget policy readerMachineContext ⟨0,2⟩ st expression environment out result events reserve)
    (motive_2 := fun st arguments environment out result events reserve _ =>
      EvlisStackBudget policy readerMachineContext ⟨0,2⟩ st arguments environment out result events reserve)
    (motive_3 := fun st clauses environment out result events reserve _ =>
      EvconStackBudget policy readerMachineContext ⟨0,2⟩ st clauses environment out result events reserve)
    (motive_4 := fun st function arguments environment out result events reserve _ =>
      ApplyStackBudget policy readerMachineContext ⟨0,2⟩ st function arguments environment out result events reserve)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ budget
  runtime_resource_budget_erasure_branches

/-- Resource-annotated Apply retains the exact original reserve and states. -/
theorem runtime_apply_resource_budget_erases {policy : StackPolicy} {limit : Nat}
    {st out : RuntimeEvalState} {function arguments environment result : Ptr} {events : List BiosEvent} {reserve : Nat}
    (budget : RuntimeApplyResourceBudget policy limit st function arguments environment out result events reserve) :
    ApplyStackBudget policy readerMachineContext ⟨0,2⟩ st function arguments environment out result events reserve := by
  refine RuntimeApplyResourceBudget.rec
    (motive_1 := fun st expression environment out result events reserve _ =>
      EvalStackBudget policy readerMachineContext ⟨0,2⟩ st expression environment out result events reserve)
    (motive_2 := fun st arguments environment out result events reserve _ =>
      EvlisStackBudget policy readerMachineContext ⟨0,2⟩ st arguments environment out result events reserve)
    (motive_3 := fun st clauses environment out result events reserve _ =>
      EvconStackBudget policy readerMachineContext ⟨0,2⟩ st clauses environment out result events reserve)
    (motive_4 := fun st function arguments environment out result events reserve _ =>
      ApplyStackBudget policy readerMachineContext ⟨0,2⟩ st function arguments environment out result events reserve)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ budget
  runtime_resource_budget_erasure_branches

/-- Erasing both annotations yields the existing full concrete Eval semantics. -/
theorem runtime_eval_resource_budget_semantics {policy : StackPolicy} {limit : Nat}
    {st out : RuntimeEvalState} {expression environment result : Ptr} {events : List BiosEvent} {reserve : Nat}
    (budget : RuntimeEvalResourceBudget policy limit st expression environment out result events reserve) :
    AssemblyConcrete.Eval readerMachineContext ⟨0,2⟩ st expression environment out result events :=
  eval_stack_budget_erases (runtime_eval_resource_budget_erases budget)

/-- Erasing both annotations yields the existing full concrete Evlis semantics. -/
theorem runtime_evlis_resource_budget_semantics {policy : StackPolicy} {limit : Nat}
    {st out : RuntimeEvalState} {arguments environment result : Ptr} {events : List BiosEvent} {reserve : Nat}
    (budget : RuntimeEvlisResourceBudget policy limit st arguments environment out result events reserve) :
    AssemblyConcrete.Evlis readerMachineContext ⟨0,2⟩ st arguments environment out result events :=
  evlis_stack_budget_erases (runtime_evlis_resource_budget_erases budget)

/-- Erasing both annotations yields the existing full concrete Evcon semantics. -/
theorem runtime_evcon_resource_budget_semantics {policy : StackPolicy} {limit : Nat}
    {st out : RuntimeEvalState} {clauses environment result : Ptr} {events : List BiosEvent} {reserve : Nat}
    (budget : RuntimeEvconResourceBudget policy limit st clauses environment out result events reserve) :
    AssemblyConcrete.Evcon readerMachineContext ⟨0,2⟩ st clauses environment out result events :=
  evcon_stack_budget_erases (runtime_evcon_resource_budget_erases budget)

/-- Erasing both annotations yields the existing full concrete Apply semantics. -/
theorem runtime_apply_resource_budget_semantics {policy : StackPolicy} {limit : Nat}
    {st out : RuntimeEvalState} {function arguments environment result : Ptr} {events : List BiosEvent} {reserve : Nat}
    (budget : RuntimeApplyResourceBudget policy limit st function arguments environment out result events reserve) :
    AssemblyConcrete.Apply readerMachineContext ⟨0,2⟩ st function arguments environment out result events :=
  apply_stack_budget_erases (runtime_apply_resource_budget_erases budget)

end SectorLisp.X86

#print axioms SectorLisp.X86.runtime_eval_resource_budget_erases
#print axioms SectorLisp.X86.runtime_evlis_resource_budget_erases
#print axioms SectorLisp.X86.runtime_evcon_resource_budget_erases
#print axioms SectorLisp.X86.runtime_apply_resource_budget_erases
#print axioms SectorLisp.X86.runtime_eval_resource_budget_semantics
#print axioms SectorLisp.X86.runtime_evlis_resource_budget_semantics
#print axioms SectorLisp.X86.runtime_evcon_resource_budget_semantics
#print axioms SectorLisp.X86.runtime_apply_resource_budget_semantics
