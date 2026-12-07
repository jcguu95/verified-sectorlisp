import SectorLisp.AssemblyConcreteEval

namespace SectorLisp.AssemblyConcrete

set_option maxRecDepth 16384
set_option maxHeartbeats 40000000

macro "concrete_eval_projection_branches" readerContext:term:max printContext:term:max : tactic => `(tactic| (
  next =>
    intro st environment
    exact AssemblyLisp.CarFirst.Eval.nil st.eval environment
  next =>
    intro st symbol environment result nonNil lookup
    exact AssemblyLisp.CarFirst.Eval.symbol nonNil lookup
  next =>
    intro st address arguments environment value rest expressionCell argumentCell
    exact AssemblyLisp.CarFirst.Eval.quoted expressionCell argumentCell
  next =>
    intro st out address clauses environment result events expressionCell conditional conditionalIH
    exact AssemblyLisp.CarFirst.Eval.conditional expressionCell conditionalIH
  next =>
    intro st st1 st2 address function arguments environment values result firstEvents secondEvents heap next root
      expressionCell notQuote notCond sequenced applied collected sequencedIH appliedIH
    exact AssemblyLisp.CarFirst.Eval.application expressionCell notQuote notCond sequencedIH appliedIH
      collected
  next =>
    intro st environment
    exact AssemblyLisp.CarFirst.Evlis.nil st.eval environment
  next =>
    intro st st1 st2 arguments expression savedTail environment value values firstEvents secondEvents
      nonNil fields evaluated remaining evaluatedIH remainingIH
    exact AssemblyLisp.CarFirst.Evlis.cons nonNil fields evaluatedIH remainingIH
  next =>
    intro st st1 st2 clauses clause rest test payload environment predicate currentClause currentRest ignored
      bodyTail body bodyRest result firstEvents secondEvents clausesCell testCell tested positive
      currentCell currentFields bodyFields chosen testedIH chosenIH
    exact AssemblyLisp.CarFirst.Evcon.selected clausesCell testCell testedIH positive currentCell currentFields bodyFields chosenIH
  next =>
    intro st st1 st2 clauses clause rest test payload environment ignored tail result firstEvents secondEvents
      clausesCell testCell tested currentCell remaining testedIH remainingIH
    exact AssemblyLisp.CarFirst.Evcon.skipped clausesCell testCell testedIH currentCell remainingIH
  next =>
    intro st data out address arguments environment tag functionTail parameters savedBodyTail ignored bodyTail body rest
      extended result events functionCell parameterCell paired currentTail currentBody evaluated evaluatedIH
    exact AssemblyLisp.CarFirst.Apply.anonymous functionCell parameterCell paired currentTail currentBody evaluatedIH
  next =>
    intro st out symbol arguments environment function result events kind lookup applied appliedIH
    exact AssemblyLisp.CarFirst.Apply.resolve kind lookup appliedIH
  next =>
    intro st symbol arguments environment p tail q rest kind fields tailFields
    exact AssemblyLisp.CarFirst.Apply.eq kind fields tailFields
  next =>
    intro st symbol arguments environment p tail q rest kind fields tailFields
    exact AssemblyLisp.CarFirst.Apply.cons kind fields tailFields
  next =>
    intro st symbol arguments environment p rest kind fields
    exact AssemblyLisp.CarFirst.Apply.atom kind fields
  next =>
    intro st symbol arguments environment p rest x y kind fields objectFields
    exact AssemblyLisp.CarFirst.Apply.car kind fields objectFields
  next =>
    intro st symbol arguments environment p rest x y kind fields objectFields
    exact AssemblyLisp.CarFirst.Apply.cdr kind fields objectFields
  next =>
    intro st out symbol arguments environment p rest result events kind fields primitive
    exact AssemblyLisp.CarFirst.Apply.read kind fields (read_effect_projects $printContext primitive)
  next =>
    intro st out symbol arguments environment p rest result events kind fields primitive
    exact AssemblyLisp.CarFirst.Apply.print kind fields (print_effect_projects $readerContext primitive)
))

/-- Every concrete finite Eval derivation projects to the existing car-first
semantics with the exact evaluator states, pointer identity and BIOS events. -/
theorem eval_projects {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {st out : RuntimeEvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    (run : Eval readerContext printContext st expression environment out result events) :
    AssemblyLisp.CarFirst.Eval (projectedEffects readerContext printContext) st.eval expression environment out.eval result events := by
  refine Eval.rec
    (motive_1 := fun st expression environment out result events _ => AssemblyLisp.CarFirst.Eval (projectedEffects readerContext printContext) st.eval expression environment out.eval result events)
    (motive_2 := fun st arguments environment out result events _ => AssemblyLisp.CarFirst.Evlis (projectedEffects readerContext printContext) st.eval arguments environment out.eval result events)
    (motive_3 := fun st clauses environment out result events _ => AssemblyLisp.CarFirst.Evcon (projectedEffects readerContext printContext) st.eval clauses environment out.eval result events)
    (motive_4 := fun st function arguments environment out result events _ => AssemblyLisp.CarFirst.Apply (projectedEffects readerContext printContext) st.eval function arguments environment out.eval result events)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  concrete_eval_projection_branches readerContext printContext

/-- Every concrete finite Evlis derivation projects to the existing car-first
semantics with the exact evaluator states, pointer identity and BIOS events. -/
theorem evlis_projects {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {st out : RuntimeEvalState} {arguments environment result : Ptr} {events : List X86.BiosEvent}
    (run : Evlis readerContext printContext st arguments environment out result events) :
    AssemblyLisp.CarFirst.Evlis (projectedEffects readerContext printContext) st.eval arguments environment out.eval result events := by
  refine Evlis.rec
    (motive_1 := fun st expression environment out result events _ => AssemblyLisp.CarFirst.Eval (projectedEffects readerContext printContext) st.eval expression environment out.eval result events)
    (motive_2 := fun st arguments environment out result events _ => AssemblyLisp.CarFirst.Evlis (projectedEffects readerContext printContext) st.eval arguments environment out.eval result events)
    (motive_3 := fun st clauses environment out result events _ => AssemblyLisp.CarFirst.Evcon (projectedEffects readerContext printContext) st.eval clauses environment out.eval result events)
    (motive_4 := fun st function arguments environment out result events _ => AssemblyLisp.CarFirst.Apply (projectedEffects readerContext printContext) st.eval function arguments environment out.eval result events)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  concrete_eval_projection_branches readerContext printContext

/-- Every concrete finite Evcon derivation projects to the existing car-first
semantics with the exact evaluator states, pointer identity and BIOS events. -/
theorem evcon_projects {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {st out : RuntimeEvalState} {clauses environment result : Ptr} {events : List X86.BiosEvent}
    (run : Evcon readerContext printContext st clauses environment out result events) :
    AssemblyLisp.CarFirst.Evcon (projectedEffects readerContext printContext) st.eval clauses environment out.eval result events := by
  refine Evcon.rec
    (motive_1 := fun st expression environment out result events _ => AssemblyLisp.CarFirst.Eval (projectedEffects readerContext printContext) st.eval expression environment out.eval result events)
    (motive_2 := fun st arguments environment out result events _ => AssemblyLisp.CarFirst.Evlis (projectedEffects readerContext printContext) st.eval arguments environment out.eval result events)
    (motive_3 := fun st clauses environment out result events _ => AssemblyLisp.CarFirst.Evcon (projectedEffects readerContext printContext) st.eval clauses environment out.eval result events)
    (motive_4 := fun st function arguments environment out result events _ => AssemblyLisp.CarFirst.Apply (projectedEffects readerContext printContext) st.eval function arguments environment out.eval result events)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  concrete_eval_projection_branches readerContext printContext

/-- Every concrete finite Apply derivation projects to the existing car-first
semantics with the exact evaluator states, pointer identity and BIOS events. -/
theorem apply_projects {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {st out : RuntimeEvalState} {function arguments environment result : Ptr} {events : List X86.BiosEvent}
    (run : Apply readerContext printContext st function arguments environment out result events) :
    AssemblyLisp.CarFirst.Apply (projectedEffects readerContext printContext) st.eval function arguments environment out.eval result events := by
  refine Apply.rec
    (motive_1 := fun st expression environment out result events _ => AssemblyLisp.CarFirst.Eval (projectedEffects readerContext printContext) st.eval expression environment out.eval result events)
    (motive_2 := fun st arguments environment out result events _ => AssemblyLisp.CarFirst.Evlis (projectedEffects readerContext printContext) st.eval arguments environment out.eval result events)
    (motive_3 := fun st clauses environment out result events _ => AssemblyLisp.CarFirst.Evcon (projectedEffects readerContext printContext) st.eval clauses environment out.eval result events)
    (motive_4 := fun st function arguments environment out result events _ => AssemblyLisp.CarFirst.Apply (projectedEffects readerContext printContext) st.eval function arguments environment out.eval result events)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  concrete_eval_projection_branches readerContext printContext

end SectorLisp.AssemblyConcrete

#print axioms SectorLisp.AssemblyConcrete.eval_projects
#print axioms SectorLisp.AssemblyConcrete.evlis_projects
#print axioms SectorLisp.AssemblyConcrete.evcon_projects
#print axioms SectorLisp.AssemblyConcrete.apply_projects
