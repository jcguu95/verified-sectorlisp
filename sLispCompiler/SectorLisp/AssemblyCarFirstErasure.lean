import SectorLisp.AssemblyCarFirstEval

namespace SectorLisp.AssemblyLisp.CarFirst

set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

macro "car_first_erasure_branches" : tactic => `(tactic| (
  next =>
    intro st environment
    exact AssemblyLisp.Eval.nil st environment
  next =>
    intro st symbol environment result nonNil lookup
    exact AssemblyLisp.Eval.symbol nonNil lookup
  next =>
    intro st address arguments environment value rest expressionCell argumentCell
    exact AssemblyLisp.Eval.quoted expressionCell argumentCell
  next =>
    intro st out address clauses environment result events expressionCell conditional conditionalIH
    exact AssemblyLisp.Eval.conditional expressionCell conditionalIH
  next =>
    intro st st1 st2 address function arguments environment values result firstEvents secondEvents heap next root
      expressionCell notQuote notCond sequenced applied collected sequencedIH appliedIH
    exact AssemblyLisp.Eval.application expressionCell notQuote notCond sequencedIH appliedIH
      (car_first_heap_collect_erases collected)
  next =>
    intro st environment
    exact AssemblyLisp.Evlis.nil st environment
  next =>
    intro st st1 st2 arguments expression savedTail environment value values firstEvents secondEvents
      nonNil fields evaluated remaining evaluatedIH remainingIH
    exact AssemblyLisp.Evlis.cons nonNil fields evaluatedIH remainingIH
  next =>
    intro st st1 st2 clauses clause rest test payload environment predicate currentClause currentRest ignored
      bodyTail body bodyRest result firstEvents secondEvents clausesCell testCell tested positive
      currentCell currentFields bodyFields chosen testedIH chosenIH
    exact AssemblyLisp.Evcon.selected clausesCell testCell testedIH positive currentCell currentFields bodyFields chosenIH
  next =>
    intro st st1 st2 clauses clause rest test payload environment ignored tail result firstEvents secondEvents
      clausesCell testCell tested currentCell remaining testedIH remainingIH
    exact AssemblyLisp.Evcon.skipped clausesCell testCell testedIH currentCell remainingIH
  next =>
    intro st data out address arguments environment tag functionTail parameters savedBodyTail ignored bodyTail body rest
      extended result events functionCell parameterCell paired currentTail currentBody evaluated evaluatedIH
    exact AssemblyLisp.Apply.anonymous functionCell parameterCell paired currentTail currentBody evaluatedIH
  next =>
    intro st out symbol arguments environment function result events kind lookup applied appliedIH
    exact AssemblyLisp.Apply.resolve kind lookup appliedIH
  next =>
    intro st symbol arguments environment p tail q rest kind fields tailFields
    exact AssemblyLisp.Apply.eq kind fields tailFields
  next =>
    intro st symbol arguments environment p tail q rest kind fields tailFields
    exact AssemblyLisp.Apply.cons kind fields tailFields
  next =>
    intro st symbol arguments environment p rest kind fields
    exact AssemblyLisp.Apply.atom kind fields
  next =>
    intro st symbol arguments environment p rest x y kind fields objectFields
    exact AssemblyLisp.Apply.car kind fields objectFields
  next =>
    intro st symbol arguments environment p rest x y kind fields objectFields
    exact AssemblyLisp.Apply.cdr kind fields objectFields
  next =>
    intro st out symbol arguments environment p rest result events kind fields primitive
    exact AssemblyLisp.Apply.read kind fields primitive
  next =>
    intro st out symbol arguments environment p rest result events kind fields primitive
    exact AssemblyLisp.Apply.print kind fields primitive
))

/-- Erasure preserves exact output state, root identity and events. The broad
existing semantics are reused without equating alternative GC allocations. -/
theorem eval_erases {effects : PrimitiveEffects} {st out : EvalState}
    {expression environment result : Ptr} {events : List X86.BiosEvent}
    (run : Eval effects st expression environment out result events) :
    AssemblyLisp.Eval effects st expression environment out result events := by
  refine Eval.rec
    (motive_1 := fun st expression environment out result events _ => AssemblyLisp.Eval effects st expression environment out result events)
    (motive_2 := fun st arguments environment out result events _ => AssemblyLisp.Evlis effects st arguments environment out result events)
    (motive_3 := fun st clauses environment out result events _ => AssemblyLisp.Evcon effects st clauses environment out result events)
    (motive_4 := fun st function arguments environment out result events _ => AssemblyLisp.Apply effects st function arguments environment out result events)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  car_first_erasure_branches

theorem evlis_erases {effects : PrimitiveEffects} {st out : EvalState}
    {arguments environment result : Ptr} {events : List X86.BiosEvent}
    (run : Evlis effects st arguments environment out result events) :
    AssemblyLisp.Evlis effects st arguments environment out result events := by
  refine Evlis.rec
    (motive_1 := fun st expression environment out result events _ => AssemblyLisp.Eval effects st expression environment out result events)
    (motive_2 := fun st arguments environment out result events _ => AssemblyLisp.Evlis effects st arguments environment out result events)
    (motive_3 := fun st clauses environment out result events _ => AssemblyLisp.Evcon effects st clauses environment out result events)
    (motive_4 := fun st function arguments environment out result events _ => AssemblyLisp.Apply effects st function arguments environment out result events)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  car_first_erasure_branches

theorem evcon_erases {effects : PrimitiveEffects} {st out : EvalState}
    {clauses environment result : Ptr} {events : List X86.BiosEvent}
    (run : Evcon effects st clauses environment out result events) :
    AssemblyLisp.Evcon effects st clauses environment out result events := by
  refine Evcon.rec
    (motive_1 := fun st expression environment out result events _ => AssemblyLisp.Eval effects st expression environment out result events)
    (motive_2 := fun st arguments environment out result events _ => AssemblyLisp.Evlis effects st arguments environment out result events)
    (motive_3 := fun st clauses environment out result events _ => AssemblyLisp.Evcon effects st clauses environment out result events)
    (motive_4 := fun st function arguments environment out result events _ => AssemblyLisp.Apply effects st function arguments environment out result events)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  car_first_erasure_branches

theorem apply_erases {effects : PrimitiveEffects} {st out : EvalState}
    {function arguments environment result : Ptr} {events : List X86.BiosEvent}
    (run : Apply effects st function arguments environment out result events) :
    AssemblyLisp.Apply effects st function arguments environment out result events := by
  refine Apply.rec
    (motive_1 := fun st expression environment out result events _ => AssemblyLisp.Eval effects st expression environment out result events)
    (motive_2 := fun st arguments environment out result events _ => AssemblyLisp.Evlis effects st arguments environment out result events)
    (motive_3 := fun st clauses environment out result events _ => AssemblyLisp.Evcon effects st clauses environment out result events)
    (motive_4 := fun st function arguments environment out result events _ => AssemblyLisp.Apply effects st function arguments environment out result events)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  car_first_erasure_branches

end SectorLisp.AssemblyLisp.CarFirst

#print axioms SectorLisp.AssemblyLisp.CarFirst.eval_erases
#print axioms SectorLisp.AssemblyLisp.CarFirst.evlis_erases
#print axioms SectorLisp.AssemblyLisp.CarFirst.evcon_erases
#print axioms SectorLisp.AssemblyLisp.CarFirst.apply_erases
