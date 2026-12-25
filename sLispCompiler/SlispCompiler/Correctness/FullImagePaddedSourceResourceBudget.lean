/- READ scratch padding refines the resource layer required by the actual
   existing READ return contract. All18 original semantic constructors and
   reserves remain; no machine state or successful history is in this annotation.
   Original accepted resource sources/artifacts are preserved.
   Aided by Muse Spark and Codex. -/
import SectorLisp.X86.RuntimeResourceBudget
set_option autoImplicit false
namespace SectorLisp.X86
open AssemblyConcrete AssemblyPrinter
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

structure RuntimeReadPaddedLocalBounds (input output : RuntimeEvalState) (limit : Nat) : Prop where
  original : RuntimeReadLocalBounds input output limit
  padding : 32768+4*output.eval.data.next+input.eval.world.keys.length+1≤65528

theorem runtime_read_padded_local_bounds_of_padding
    {input output : RuntimeEvalState} {limit : Nat}
    (heap : output.eval.data.next<8192) (within : output.finish≤limit)
    (padding : 32768+4*output.eval.data.next+input.eval.world.keys.length+1≤65528) :
    RuntimeReadPaddedLocalBounds input output limit :=
  ⟨⟨heap,within,by omega⟩,padding⟩

/-- Arithmetic counterexample to the old scratch implication, rather than
    a claim about a particular full compiler image or successful execution. -/
theorem runtime_read_original_scratch_does_not_supply_padding :
    ¬ (∀ endpoint : Nat, endpoint<65536 → endpoint≤65528) := by
  intro implication
  have impossible := implication 65529 (by omega)
  omega

mutual
  /-- Structural semantics of the fixed assembly. Only the ordinary
  application path performs the outer collection. NIL is a direct return;
  COND is a tail transfer and does not insert the C profile's extra GC. -/
  inductive RuntimeEvalPaddedResourceBudget (policy : StackPolicy) (limit : Nat) :
      RuntimeEvalState → Ptr → Ptr → RuntimeEvalState → Ptr → List X86.BiosEvent → Nat → Prop where
    | nil (st environment) : RuntimeEvalPaddedResourceBudget policy limit st (.atom 0) environment st (.atom 0) [] 16
    | symbol {st symbol environment result} : symbol ≠ 0 →
        AssemblyLisp.Assoc st.eval.data.heap (.atom symbol) environment result →
        RuntimeEvalPaddedResourceBudget policy limit st (.atom symbol) environment st result [] 16
    | quoted {st address arguments environment value rest} :
        AssemblyLisp.fetch st.eval (.cell address) = some (.atom 12,arguments) →
        AssemblyLisp.fetch st.eval arguments = some (value,rest) →
        RuntimeEvalPaddedResourceBudget policy limit st (.cell address) environment st value [] 16
    | conditional {st out address clauses environment result events reserve} :
        AssemblyLisp.fetch st.eval (.cell address) = some (.atom 18,clauses) →
        RuntimeEvconPaddedResourceBudget policy limit st clauses environment out result events reserve →
        RuntimeEvalPaddedResourceBudget policy limit st (.cell address) environment out result events (max 16 reserve)
    | application {st st1 st2 address function arguments environment values result
        firstEvents secondEvents heap next root evlisReserve applyReserve} :
        AssemblyLisp.fetch st.eval (.cell address) = some (function,arguments) →
        function ≠ .atom 12 → function ≠ .atom 18 →
        RuntimeEvlisPaddedResourceBudget policy limit st arguments environment st1 values firstEvents evlisReserve →
        RuntimeApplyPaddedResourceBudget policy limit st1 function values environment st2 result secondEvents applyReserve →
        AssemblyLisp.CarFirstHeapCollect st.eval.data.next st2.eval.data.heap st2.eval.data.next result heap next root →
        GcStackFits policy st2 result →
        (∀ tree, Represents st2.eval.data.heap result tree → st2.eval.data.next+tree.cells<8192) →
        RuntimeEvalPaddedResourceBudget policy limit st (.cell address) environment (runtimeCollect st2 heap next) root
          (firstEvents++secondEvents)
          (applicationStackReserve policy st2 result evlisReserve applyReserve)

  /-- The original argument tail is saved before Eval and reused afterwards;
  this relation does not refetch that tail from the post-Eval heap. -/
  inductive RuntimeEvlisPaddedResourceBudget (policy : StackPolicy) (limit : Nat) :
      RuntimeEvalState → Ptr → Ptr → RuntimeEvalState → Ptr → List X86.BiosEvent → Nat → Prop where
    | nil (st environment) : RuntimeEvlisPaddedResourceBudget policy limit st (.atom 0) environment st (.atom 0) [] 16
    | cons {st st1 st2 arguments expression savedTail environment value values ev1 ev2 headReserve tailReserve} :
        arguments ≠ .atom 0 →
        AssemblyLisp.fetch st.eval arguments = some (expression,savedTail) →
        RuntimeEvalPaddedResourceBudget policy limit st expression environment st1 value ev1 headReserve →
        RuntimeEvlisPaddedResourceBudget policy limit st1 savedTail environment st2 values ev2 tailReserve →
        st2.eval.data.next+1<8192 →
        RuntimeEvlisPaddedResourceBudget policy limit st arguments environment (runtimeAlloc st2 value values)
          (.cell st2.eval.data.next) (ev1++ev2) (evlisStackReserve headReserve tailReserve)

  /-- Evcon saves the clause-list pointer. After predicate Eval, both the
  selected clause pointer and skipped tail are actual reads of the current
  heap. The selected body is then evaluated by a tail transfer. -/
  inductive RuntimeEvconPaddedResourceBudget (policy : StackPolicy) (limit : Nat) :
      RuntimeEvalState → Ptr → Ptr → RuntimeEvalState → Ptr → List X86.BiosEvent → Nat → Prop where
    | selected {st st1 st2 clauses clause rest test payload environment predicate
        currentClause currentRest ignored bodyTail body bodyRest result ev1 ev2 predicateReserve bodyReserve} :
        AssemblyLisp.fetch st.eval clauses = some (clause,rest) → AssemblyLisp.fetch st.eval clause = some (test,payload) →
        RuntimeEvalPaddedResourceBudget policy limit st test environment st1 predicate ev1 predicateReserve → predicate ≠ .atom 0 →
        AssemblyLisp.fetch st1.eval clauses = some (currentClause,currentRest) →
        AssemblyLisp.fetch st1.eval currentClause = some (ignored,bodyTail) →
        AssemblyLisp.fetch st1.eval bodyTail = some (body,bodyRest) →
        RuntimeEvalPaddedResourceBudget policy limit st1 body environment st2 result ev2 bodyReserve →
        RuntimeEvconPaddedResourceBudget policy limit st clauses environment st2 result (ev1++ev2) (evconStackReserve predicateReserve bodyReserve)
    | skipped {st st1 st2 clauses clause rest test payload environment ignored tail result ev1 ev2 predicateReserve bodyReserve} :
        AssemblyLisp.fetch st.eval clauses = some (clause,rest) → AssemblyLisp.fetch st.eval clause = some (test,payload) →
        RuntimeEvalPaddedResourceBudget policy limit st test environment st1 (.atom 0) ev1 predicateReserve →
        AssemblyLisp.fetch st1.eval clauses = some (ignored,tail) →
        RuntimeEvconPaddedResourceBudget policy limit st1 tail environment st2 result ev2 bodyReserve →
        RuntimeEvconPaddedResourceBudget policy limit st clauses environment st2 result (ev1++ev2) (evconStackReserve predicateReserve bodyReserve)

  inductive RuntimeApplyPaddedResourceBudget (policy : StackPolicy) (limit : Nat) :
      RuntimeEvalState → Ptr → Ptr → Ptr → RuntimeEvalState → Ptr → List X86.BiosEvent → Nat → Prop where
    | anonymous {st st1 st2 address arguments environment tag functionTail parameters savedBodyTail
        ignored bodyTail body rest extended result events bodyReserve} :
        AssemblyLisp.fetch st.eval (.cell address) = some (tag,functionTail) →
        AssemblyLisp.fetch st.eval functionTail = some (parameters,savedBodyTail) →
        AssemblyLisp.Pairlis st.eval.data parameters arguments environment st1 extended →
        AssemblyLisp.fetch (runtimePairlis st st1).eval functionTail = some (ignored,bodyTail) →
        AssemblyLisp.fetch (runtimePairlis st st1).eval bodyTail = some (body,rest) →
        RuntimeEvalPaddedResourceBudget policy limit (runtimePairlis st st1) body extended st2 result events bodyReserve →
        st1.next<8192 →
        RuntimeApplyPaddedResourceBudget policy limit st (.cell address) arguments environment st2 result events (max 16 bodyReserve)
    | resolve {st out symbol arguments environment function result events applyReserve} :
        AssemblyLisp.builtinKind symbol = .resolve → AssemblyLisp.Assoc st.eval.data.heap (.atom symbol) environment function →
        RuntimeApplyPaddedResourceBudget policy limit st function arguments environment out result events applyReserve →
        RuntimeApplyPaddedResourceBudget policy limit st (.atom symbol) arguments environment out result events (max 16 applyReserve)
    | eq {st symbol arguments environment p tail q rest} : AssemblyLisp.builtinKind symbol = .eq →
        AssemblyLisp.fetch st.eval arguments = some (p,tail) → AssemblyLisp.fetch st.eval tail = some (q,rest) →
        RuntimeApplyPaddedResourceBudget policy limit st (.atom symbol) arguments environment st (AssemblyLisp.eqResult p q) [] 16
    | cons {st symbol arguments environment p tail q rest} : AssemblyLisp.builtinKind symbol = .cons →
        AssemblyLisp.fetch st.eval arguments = some (p,tail) → AssemblyLisp.fetch st.eval tail = some (q,rest) →
        st.eval.data.next+1<8192 →
        RuntimeApplyPaddedResourceBudget policy limit st (.atom symbol) arguments environment (runtimeAlloc st p q) (.cell st.eval.data.next) [] 16
    | atom {st symbol arguments environment p rest} : AssemblyLisp.builtinKind symbol = .atom →
        AssemblyLisp.fetch st.eval arguments = some (p,rest) →
        RuntimeApplyPaddedResourceBudget policy limit st (.atom symbol) arguments environment st (AssemblyLisp.atomResult p) [] 16
    | car {st symbol arguments environment p rest x y} : AssemblyLisp.builtinKind symbol = .car →
        AssemblyLisp.fetch st.eval arguments = some (p,rest) → AssemblyLisp.fetch st.eval p = some (x,y) →
        RuntimeApplyPaddedResourceBudget policy limit st (.atom symbol) arguments environment st x [] 16
    | cdr {st symbol arguments environment p rest x y} : AssemblyLisp.builtinKind symbol = .cdr →
        AssemblyLisp.fetch st.eval arguments = some (p,rest) → AssemblyLisp.fetch st.eval p = some (x,y) →
        RuntimeApplyPaddedResourceBudget policy limit st (.atom symbol) arguments environment st y [] 16
    | read {st out symbol arguments environment p rest result events} :
        AssemblyLisp.builtinKind symbol = .read → AssemblyLisp.fetch st.eval arguments = some (p,rest) →
        ReadStackFits policy readerMachineContext st arguments p environment out result events →
        RuntimeReadPaddedLocalBounds st out limit →
        RuntimeApplyPaddedResourceBudget policy limit st (.atom symbol) arguments environment out result events (max 16 (policy.readReserve st arguments))
    | print {st out symbol arguments environment p rest result events} :
        AssemblyLisp.builtinKind symbol = .print → AssemblyLisp.fetch st.eval arguments = some (p,rest) →
        PrintStackFits policy ⟨0,2⟩ st arguments p environment out result events →
        RuntimeApplyPaddedResourceBudget policy limit st (.atom symbol) arguments environment out result events (max 16 (policy.printReserve st arguments))
end

macro "runtime_padded_resource_budget_erasure_branches" : tactic => `(tactic| (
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
      expressionCell notQuote notCond sequenced applied collected gcFit capacity sequencedIH appliedIH
    exact RuntimeEvalResourceBudget.application expressionCell notQuote notCond sequencedIH appliedIH
      collected gcFit capacity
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
    exact RuntimeApplyResourceBudget.read kind fields fits bounds.original
  next =>
    intro st out symbol arguments environment p rest result events kind fields fits
    exact RuntimeApplyResourceBudget.print kind fields fits
))

/-- Resource-annotated Eval retains the exact original reserve and states. -/
theorem runtime_eval_padded_resource_budget_erases {policy : StackPolicy} {limit : Nat}
    {st out : RuntimeEvalState} {expression environment result : Ptr} {events : List BiosEvent} {reserve : Nat}
    (budget : RuntimeEvalPaddedResourceBudget policy limit st expression environment out result events reserve) :
    RuntimeEvalResourceBudget policy limit st expression environment out result events reserve := by
  refine RuntimeEvalPaddedResourceBudget.rec
    (motive_1 := fun st expression environment out result events reserve _ =>
      RuntimeEvalResourceBudget policy limit st expression environment out result events reserve)
    (motive_2 := fun st arguments environment out result events reserve _ =>
      RuntimeEvlisResourceBudget policy limit st arguments environment out result events reserve)
    (motive_3 := fun st clauses environment out result events reserve _ =>
      RuntimeEvconResourceBudget policy limit st clauses environment out result events reserve)
    (motive_4 := fun st function arguments environment out result events reserve _ =>
      RuntimeApplyResourceBudget policy limit st function arguments environment out result events reserve)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ budget
  runtime_padded_resource_budget_erasure_branches

/-- Resource-annotated Evlis retains the exact original reserve and states. -/
theorem runtime_evlis_padded_resource_budget_erases {policy : StackPolicy} {limit : Nat}
    {st out : RuntimeEvalState} {arguments environment result : Ptr} {events : List BiosEvent} {reserve : Nat}
    (budget : RuntimeEvlisPaddedResourceBudget policy limit st arguments environment out result events reserve) :
    RuntimeEvlisResourceBudget policy limit st arguments environment out result events reserve := by
  refine RuntimeEvlisPaddedResourceBudget.rec
    (motive_1 := fun st expression environment out result events reserve _ =>
      RuntimeEvalResourceBudget policy limit st expression environment out result events reserve)
    (motive_2 := fun st arguments environment out result events reserve _ =>
      RuntimeEvlisResourceBudget policy limit st arguments environment out result events reserve)
    (motive_3 := fun st clauses environment out result events reserve _ =>
      RuntimeEvconResourceBudget policy limit st clauses environment out result events reserve)
    (motive_4 := fun st function arguments environment out result events reserve _ =>
      RuntimeApplyResourceBudget policy limit st function arguments environment out result events reserve)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ budget
  runtime_padded_resource_budget_erasure_branches

/-- Resource-annotated Evcon retains the exact original reserve and states. -/
theorem runtime_evcon_padded_resource_budget_erases {policy : StackPolicy} {limit : Nat}
    {st out : RuntimeEvalState} {clauses environment result : Ptr} {events : List BiosEvent} {reserve : Nat}
    (budget : RuntimeEvconPaddedResourceBudget policy limit st clauses environment out result events reserve) :
    RuntimeEvconResourceBudget policy limit st clauses environment out result events reserve := by
  refine RuntimeEvconPaddedResourceBudget.rec
    (motive_1 := fun st expression environment out result events reserve _ =>
      RuntimeEvalResourceBudget policy limit st expression environment out result events reserve)
    (motive_2 := fun st arguments environment out result events reserve _ =>
      RuntimeEvlisResourceBudget policy limit st arguments environment out result events reserve)
    (motive_3 := fun st clauses environment out result events reserve _ =>
      RuntimeEvconResourceBudget policy limit st clauses environment out result events reserve)
    (motive_4 := fun st function arguments environment out result events reserve _ =>
      RuntimeApplyResourceBudget policy limit st function arguments environment out result events reserve)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ budget
  runtime_padded_resource_budget_erasure_branches

/-- Resource-annotated Apply retains the exact original reserve and states. -/
theorem runtime_apply_padded_resource_budget_erases {policy : StackPolicy} {limit : Nat}
    {st out : RuntimeEvalState} {function arguments environment result : Ptr} {events : List BiosEvent} {reserve : Nat}
    (budget : RuntimeApplyPaddedResourceBudget policy limit st function arguments environment out result events reserve) :
    RuntimeApplyResourceBudget policy limit st function arguments environment out result events reserve := by
  refine RuntimeApplyPaddedResourceBudget.rec
    (motive_1 := fun st expression environment out result events reserve _ =>
      RuntimeEvalResourceBudget policy limit st expression environment out result events reserve)
    (motive_2 := fun st arguments environment out result events reserve _ =>
      RuntimeEvlisResourceBudget policy limit st arguments environment out result events reserve)
    (motive_3 := fun st clauses environment out result events reserve _ =>
      RuntimeEvconResourceBudget policy limit st clauses environment out result events reserve)
    (motive_4 := fun st function arguments environment out result events reserve _ =>
      RuntimeApplyResourceBudget policy limit st function arguments environment out result events reserve)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ budget
  runtime_padded_resource_budget_erasure_branches


/-- Atomic-field separation is already supplied by the original recursive
    source invariant and needs no machine-return premise. -/
theorem runtime_read_padded_original_fields {input : RuntimeEvalState}
    (invariant : RuntimeRecursiveInvariant input) :
    ∀ symbol car cdr, input.eval.atomicFields symbol=some (car,cdr) → symbol+3<input.finish :=
  invariant.fieldsBefore
end SectorLisp.X86

#print axioms SectorLisp.X86.runtime_read_padded_local_bounds_of_padding
#print axioms SectorLisp.X86.runtime_read_original_scratch_does_not_supply_padding
#print axioms SectorLisp.X86.runtime_read_padded_original_fields
#print axioms SectorLisp.X86.runtime_eval_padded_resource_budget_erases
#print axioms SectorLisp.X86.runtime_evlis_padded_resource_budget_erases
#print axioms SectorLisp.X86.runtime_evcon_padded_resource_budget_erases
#print axioms SectorLisp.X86.runtime_apply_padded_resource_budget_erases
