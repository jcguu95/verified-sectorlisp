import SectorLisp.AssemblyConcreteStackBudget

namespace SectorLisp.AssemblyConcrete

set_option maxRecDepth 16384
set_option maxHeartbeats 40000000

macro "concrete_stack_erasure_branches" : tactic => `(tactic| (
  next =>
    intro st environment
    exact Eval.nil st environment
  next =>
    intro st symbol environment result nonNil lookup
    exact Eval.symbol nonNil lookup
  next =>
    intro st address arguments environment value rest expressionCell argumentCell
    exact Eval.quoted expressionCell argumentCell
  next =>
    intro st out address clauses environment result events reserve expressionCell conditional conditionalIH
    exact Eval.conditional expressionCell conditionalIH
  next =>
    intro st st1 st2 address function arguments environment values result firstEvents secondEvents heap next root evlisReserve applyReserve
      expressionCell notQuote notCond sequenced applied collected sequencedIH appliedIH
    exact Eval.application expressionCell notQuote notCond sequencedIH appliedIH
      collected
  next =>
    intro st environment
    exact Evlis.nil st environment
  next =>
    intro st st1 st2 arguments expression savedTail environment value values firstEvents secondEvents headReserve tailReserve
      nonNil fields evaluated remaining evaluatedIH remainingIH
    exact Evlis.cons nonNil fields evaluatedIH remainingIH
  next =>
    intro st st1 st2 clauses clause rest test payload environment predicate currentClause currentRest ignored
      bodyTail body bodyRest result firstEvents secondEvents predicateReserve bodyReserve clausesCell testCell tested positive
      currentCell currentFields bodyFields chosen testedIH chosenIH
    exact Evcon.selected clausesCell testCell testedIH positive currentCell currentFields bodyFields chosenIH
  next =>
    intro st st1 st2 clauses clause rest test payload environment ignored tail result firstEvents secondEvents predicateReserve bodyReserve
      clausesCell testCell tested currentCell remaining testedIH remainingIH
    exact Evcon.skipped clausesCell testCell testedIH currentCell remainingIH
  next =>
    intro st data out address arguments environment tag functionTail parameters savedBodyTail ignored bodyTail body rest
      extended result events bodyReserve functionCell parameterCell paired currentTail currentBody evaluated evaluatedIH
    exact Apply.anonymous functionCell parameterCell paired currentTail currentBody evaluatedIH
  next =>
    intro st out symbol arguments environment function result events applyReserve kind lookup applied appliedIH
    exact Apply.resolve kind lookup appliedIH
  next =>
    intro st symbol arguments environment p tail q rest kind fields tailFields
    exact Apply.eq kind fields tailFields
  next =>
    intro st symbol arguments environment p tail q rest kind fields tailFields
    exact Apply.cons kind fields tailFields
  next =>
    intro st symbol arguments environment p rest kind fields
    exact Apply.atom kind fields
  next =>
    intro st symbol arguments environment p rest x y kind fields objectFields
    exact Apply.car kind fields objectFields
  next =>
    intro st symbol arguments environment p rest x y kind fields objectFields
    exact Apply.cdr kind fields objectFields
  next =>
    intro st out symbol arguments environment p rest result events kind fields primitive
    exact Apply.read kind fields primitive
  next =>
    intro st out symbol arguments environment p rest result events kind fields primitive
    exact Apply.print kind fields primitive
))

macro "concrete_stack_existence_branches" : tactic => `(tactic| (
  next =>
    intro st environment
    exact ⟨_, EvalStackBudget.nil st environment⟩

  next =>
    intro st symbol environment result nonNil lookup
    exact ⟨_, EvalStackBudget.symbol nonNil lookup⟩

  next =>
    intro st address arguments environment value rest expressionCell argumentCell
    exact ⟨_, EvalStackBudget.quoted expressionCell argumentCell⟩

  next =>
    intro st out address clauses environment result events expressionCell conditional conditionalIH
    obtain ⟨conditionalIHReserve,conditionalIHBudget⟩ := conditionalIH
    exact ⟨_, EvalStackBudget.conditional expressionCell conditionalIHBudget⟩

  next =>
    intro st st1 st2 address function arguments environment values result firstEvents secondEvents heap next root
      expressionCell notQuote notCond sequenced applied collected sequencedIH appliedIH
    obtain ⟨sequencedIHReserve,sequencedIHBudget⟩ := sequencedIH
    obtain ⟨appliedIHReserve,appliedIHBudget⟩ := appliedIH
    exact ⟨_, EvalStackBudget.application expressionCell notQuote notCond sequencedIHBudget appliedIHBudget
      collected⟩

  next =>
    intro st environment
    exact ⟨_, EvlisStackBudget.nil st environment⟩

  next =>
    intro st st1 st2 arguments expression savedTail environment value values firstEvents secondEvents
      nonNil fields evaluated remaining evaluatedIH remainingIH
    obtain ⟨evaluatedIHReserve,evaluatedIHBudget⟩ := evaluatedIH
    obtain ⟨remainingIHReserve,remainingIHBudget⟩ := remainingIH
    exact ⟨_, EvlisStackBudget.cons nonNil fields evaluatedIHBudget remainingIHBudget⟩

  next =>
    intro st st1 st2 clauses clause rest test payload environment predicate currentClause currentRest ignored
      bodyTail body bodyRest result firstEvents secondEvents clausesCell testCell tested positive
      currentCell currentFields bodyFields chosen testedIH chosenIH
    obtain ⟨testedIHReserve,testedIHBudget⟩ := testedIH
    obtain ⟨chosenIHReserve,chosenIHBudget⟩ := chosenIH
    exact ⟨_, EvconStackBudget.selected clausesCell testCell testedIHBudget positive currentCell currentFields bodyFields chosenIHBudget⟩

  next =>
    intro st st1 st2 clauses clause rest test payload environment ignored tail result firstEvents secondEvents
      clausesCell testCell tested currentCell remaining testedIH remainingIH
    obtain ⟨testedIHReserve,testedIHBudget⟩ := testedIH
    obtain ⟨remainingIHReserve,remainingIHBudget⟩ := remainingIH
    exact ⟨_, EvconStackBudget.skipped clausesCell testCell testedIHBudget currentCell remainingIHBudget⟩

  next =>
    intro st data out address arguments environment tag functionTail parameters savedBodyTail ignored bodyTail body rest
      extended result events functionCell parameterCell paired currentTail currentBody evaluated evaluatedIH
    obtain ⟨evaluatedIHReserve,evaluatedIHBudget⟩ := evaluatedIH
    exact ⟨_, ApplyStackBudget.anonymous functionCell parameterCell paired currentTail currentBody evaluatedIHBudget⟩

  next =>
    intro st out symbol arguments environment function result events kind lookup applied appliedIH
    obtain ⟨appliedIHReserve,appliedIHBudget⟩ := appliedIH
    exact ⟨_, ApplyStackBudget.resolve kind lookup appliedIHBudget⟩

  next =>
    intro st symbol arguments environment p tail q rest kind fields tailFields
    exact ⟨_, ApplyStackBudget.eq kind fields tailFields⟩

  next =>
    intro st symbol arguments environment p tail q rest kind fields tailFields
    exact ⟨_, ApplyStackBudget.cons kind fields tailFields⟩

  next =>
    intro st symbol arguments environment p rest kind fields
    exact ⟨_, ApplyStackBudget.atom kind fields⟩

  next =>
    intro st symbol arguments environment p rest x y kind fields objectFields
    exact ⟨_, ApplyStackBudget.car kind fields objectFields⟩

  next =>
    intro st symbol arguments environment p rest x y kind fields objectFields
    exact ⟨_, ApplyStackBudget.cdr kind fields objectFields⟩

  next =>
    intro st out symbol arguments environment p rest result events kind fields primitive
    exact ⟨_, ApplyStackBudget.read kind fields primitive⟩

  next =>
    intro st out symbol arguments environment p rest result events kind fields primitive
    exact ⟨_, ApplyStackBudget.print kind fields primitive⟩
))

/-- Erasing a reserve annotation retains the exact concrete semantics. -/
theorem eval_stack_budget_erases {policy : StackPolicy}
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {st out : RuntimeEvalState} {expression environment result : Ptr} {events : List X86.BiosEvent} {reserve : Nat}
    (budget : EvalStackBudget policy readerContext printContext st expression environment out result events reserve) :
    Eval readerContext printContext st expression environment out result events := by
  refine EvalStackBudget.rec
    (motive_1 := fun st expression environment out result events reserve _ => Eval readerContext printContext st expression environment out result events)
    (motive_2 := fun st arguments environment out result events reserve _ => Evlis readerContext printContext st arguments environment out result events)
    (motive_3 := fun st clauses environment out result events reserve _ => Evcon readerContext printContext st clauses environment out result events)
    (motive_4 := fun st function arguments environment out result events reserve _ => Apply readerContext printContext st function arguments environment out result events)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ budget
  concrete_stack_erasure_branches

/-- Every finite concrete derivation admits a syntactic reserve for any
local policy. Adequacy of that policy for the machine is a separate premise. -/
theorem eval_has_stack_budget (policy : StackPolicy)
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {st out : RuntimeEvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    (run : Eval readerContext printContext st expression environment out result events) :
    ∃ reserve, EvalStackBudget policy readerContext printContext st expression environment out result events reserve := by
  refine Eval.rec
    (motive_1 := fun st expression environment out result events _ => ∃ reserve, EvalStackBudget policy readerContext printContext st expression environment out result events reserve)
    (motive_2 := fun st arguments environment out result events _ => ∃ reserve, EvlisStackBudget policy readerContext printContext st arguments environment out result events reserve)
    (motive_3 := fun st clauses environment out result events _ => ∃ reserve, EvconStackBudget policy readerContext printContext st clauses environment out result events reserve)
    (motive_4 := fun st function arguments environment out result events _ => ∃ reserve, ApplyStackBudget policy readerContext printContext st function arguments environment out result events reserve)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  concrete_stack_existence_branches

/-- Erasing a reserve annotation retains the exact concrete semantics. -/
theorem evlis_stack_budget_erases {policy : StackPolicy}
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {st out : RuntimeEvalState} {arguments environment result : Ptr} {events : List X86.BiosEvent} {reserve : Nat}
    (budget : EvlisStackBudget policy readerContext printContext st arguments environment out result events reserve) :
    Evlis readerContext printContext st arguments environment out result events := by
  refine EvlisStackBudget.rec
    (motive_1 := fun st expression environment out result events reserve _ => Eval readerContext printContext st expression environment out result events)
    (motive_2 := fun st arguments environment out result events reserve _ => Evlis readerContext printContext st arguments environment out result events)
    (motive_3 := fun st clauses environment out result events reserve _ => Evcon readerContext printContext st clauses environment out result events)
    (motive_4 := fun st function arguments environment out result events reserve _ => Apply readerContext printContext st function arguments environment out result events)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ budget
  concrete_stack_erasure_branches

/-- Every finite concrete derivation admits a syntactic reserve for any
local policy. Adequacy of that policy for the machine is a separate premise. -/
theorem evlis_has_stack_budget (policy : StackPolicy)
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {st out : RuntimeEvalState} {arguments environment result : Ptr} {events : List X86.BiosEvent}
    (run : Evlis readerContext printContext st arguments environment out result events) :
    ∃ reserve, EvlisStackBudget policy readerContext printContext st arguments environment out result events reserve := by
  refine Evlis.rec
    (motive_1 := fun st expression environment out result events _ => ∃ reserve, EvalStackBudget policy readerContext printContext st expression environment out result events reserve)
    (motive_2 := fun st arguments environment out result events _ => ∃ reserve, EvlisStackBudget policy readerContext printContext st arguments environment out result events reserve)
    (motive_3 := fun st clauses environment out result events _ => ∃ reserve, EvconStackBudget policy readerContext printContext st clauses environment out result events reserve)
    (motive_4 := fun st function arguments environment out result events _ => ∃ reserve, ApplyStackBudget policy readerContext printContext st function arguments environment out result events reserve)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  concrete_stack_existence_branches

/-- Erasing a reserve annotation retains the exact concrete semantics. -/
theorem evcon_stack_budget_erases {policy : StackPolicy}
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {st out : RuntimeEvalState} {clauses environment result : Ptr} {events : List X86.BiosEvent} {reserve : Nat}
    (budget : EvconStackBudget policy readerContext printContext st clauses environment out result events reserve) :
    Evcon readerContext printContext st clauses environment out result events := by
  refine EvconStackBudget.rec
    (motive_1 := fun st expression environment out result events reserve _ => Eval readerContext printContext st expression environment out result events)
    (motive_2 := fun st arguments environment out result events reserve _ => Evlis readerContext printContext st arguments environment out result events)
    (motive_3 := fun st clauses environment out result events reserve _ => Evcon readerContext printContext st clauses environment out result events)
    (motive_4 := fun st function arguments environment out result events reserve _ => Apply readerContext printContext st function arguments environment out result events)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ budget
  concrete_stack_erasure_branches

/-- Every finite concrete derivation admits a syntactic reserve for any
local policy. Adequacy of that policy for the machine is a separate premise. -/
theorem evcon_has_stack_budget (policy : StackPolicy)
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {st out : RuntimeEvalState} {clauses environment result : Ptr} {events : List X86.BiosEvent}
    (run : Evcon readerContext printContext st clauses environment out result events) :
    ∃ reserve, EvconStackBudget policy readerContext printContext st clauses environment out result events reserve := by
  refine Evcon.rec
    (motive_1 := fun st expression environment out result events _ => ∃ reserve, EvalStackBudget policy readerContext printContext st expression environment out result events reserve)
    (motive_2 := fun st arguments environment out result events _ => ∃ reserve, EvlisStackBudget policy readerContext printContext st arguments environment out result events reserve)
    (motive_3 := fun st clauses environment out result events _ => ∃ reserve, EvconStackBudget policy readerContext printContext st clauses environment out result events reserve)
    (motive_4 := fun st function arguments environment out result events _ => ∃ reserve, ApplyStackBudget policy readerContext printContext st function arguments environment out result events reserve)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  concrete_stack_existence_branches

/-- Erasing a reserve annotation retains the exact concrete semantics. -/
theorem apply_stack_budget_erases {policy : StackPolicy}
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {st out : RuntimeEvalState} {function arguments environment result : Ptr} {events : List X86.BiosEvent} {reserve : Nat}
    (budget : ApplyStackBudget policy readerContext printContext st function arguments environment out result events reserve) :
    Apply readerContext printContext st function arguments environment out result events := by
  refine ApplyStackBudget.rec
    (motive_1 := fun st expression environment out result events reserve _ => Eval readerContext printContext st expression environment out result events)
    (motive_2 := fun st arguments environment out result events reserve _ => Evlis readerContext printContext st arguments environment out result events)
    (motive_3 := fun st clauses environment out result events reserve _ => Evcon readerContext printContext st clauses environment out result events)
    (motive_4 := fun st function arguments environment out result events reserve _ => Apply readerContext printContext st function arguments environment out result events)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ budget
  concrete_stack_erasure_branches

/-- Every finite concrete derivation admits a syntactic reserve for any
local policy. Adequacy of that policy for the machine is a separate premise. -/
theorem apply_has_stack_budget (policy : StackPolicy)
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {st out : RuntimeEvalState} {function arguments environment result : Ptr} {events : List X86.BiosEvent}
    (run : Apply readerContext printContext st function arguments environment out result events) :
    ∃ reserve, ApplyStackBudget policy readerContext printContext st function arguments environment out result events reserve := by
  refine Apply.rec
    (motive_1 := fun st expression environment out result events _ => ∃ reserve, EvalStackBudget policy readerContext printContext st expression environment out result events reserve)
    (motive_2 := fun st arguments environment out result events _ => ∃ reserve, EvlisStackBudget policy readerContext printContext st arguments environment out result events reserve)
    (motive_3 := fun st clauses environment out result events _ => ∃ reserve, EvconStackBudget policy readerContext printContext st clauses environment out result events reserve)
    (motive_4 := fun st function arguments environment out result events _ => ∃ reserve, ApplyStackBudget policy readerContext printContext st function arguments environment out result events reserve)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  concrete_stack_existence_branches

end SectorLisp.AssemblyConcrete

#print axioms SectorLisp.AssemblyConcrete.eval_stack_budget_erases
#print axioms SectorLisp.AssemblyConcrete.eval_has_stack_budget
#print axioms SectorLisp.AssemblyConcrete.evlis_stack_budget_erases
#print axioms SectorLisp.AssemblyConcrete.evlis_has_stack_budget
#print axioms SectorLisp.AssemblyConcrete.evcon_stack_budget_erases
#print axioms SectorLisp.AssemblyConcrete.evcon_has_stack_budget
#print axioms SectorLisp.AssemblyConcrete.apply_stack_budget_erases
#print axioms SectorLisp.AssemblyConcrete.apply_has_stack_budget
