import SlispCompiler.Correctness.FullImageLanguageEvalObservations
set_option autoImplicit false
namespace SlispCompiler.Correctness.Language8086
open SectorLisp SectorLisp.X86 SectorLisp.AssemblyConcrete
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
/- Language annotations erase to the unchanged original full 8086 semantics,
   preserving exact states, pointer identity, metadata and BIOS traces.
   Aided by Muse Spark and Codex. -/
macro "language_8086_erase_branches" : tactic => `(tactic| (
  next =>
    intro st environment
    exact AssemblyConcrete.Eval.nil st environment
  next =>
    intro st symbol environment result nonNil lookup
    exact AssemblyConcrete.Eval.symbol nonNil lookup
  next =>
    intro st address arguments environment value rest expressionCell argumentCell
    exact AssemblyConcrete.Eval.quoted expressionCell argumentCell
  next =>
    intro st out address clauses environment result events observations expressionCell conditional conditionalIH
    exact AssemblyConcrete.Eval.conditional expressionCell conditionalIH
  next =>
    intro st st1 st2 address function arguments environment values result firstEvents secondEvents firstObservations secondObservations heap next root
      expressionCell notQuote notCond sequenced applied collected sequencedIH appliedIH
    exact AssemblyConcrete.Eval.application expressionCell notQuote notCond sequencedIH appliedIH
      collected
  next =>
    intro st environment
    exact AssemblyConcrete.Evlis.nil st environment
  next =>
    intro st st1 st2 arguments expression savedTail environment value values firstEvents secondEvents firstObservations secondObservations
      nonNil fields evaluated remaining evaluatedIH remainingIH
    exact AssemblyConcrete.Evlis.cons nonNil fields evaluatedIH remainingIH
  next =>
    intro st st1 st2 clauses clause rest test payload environment predicate currentClause currentRest ignored
      bodyTail body bodyRest result firstEvents secondEvents firstObservations secondObservations clausesCell testCell tested positive
      currentCell currentFields bodyFields chosen testedIH chosenIH
    exact AssemblyConcrete.Evcon.selected clausesCell testCell testedIH positive currentCell currentFields bodyFields chosenIH
  next =>
    intro st st1 st2 clauses clause rest test payload environment ignored tail result firstEvents secondEvents firstObservations secondObservations
      clausesCell testCell tested currentCell remaining testedIH remainingIH
    exact AssemblyConcrete.Evcon.skipped clausesCell testCell testedIH currentCell remainingIH
  next =>
    intro st data out address arguments environment tag functionTail parameters savedBodyTail ignored bodyTail body rest
      extended result events observations functionCell parameterCell paired currentTail currentBody evaluated evaluatedIH
    exact AssemblyConcrete.Apply.anonymous functionCell parameterCell paired currentTail currentBody evaluatedIH
  next =>
    intro st out symbol arguments environment function result events observations kind lookup applied appliedIH
    exact AssemblyConcrete.Apply.resolve kind lookup appliedIH
  next =>
    intro st symbol arguments environment p tail q rest kind fields tailFields
    exact AssemblyConcrete.Apply.eq kind fields tailFields
  next =>
    intro st symbol arguments environment p tail q rest kind fields tailFields
    exact AssemblyConcrete.Apply.cons kind fields tailFields
  next =>
    intro st symbol arguments environment p rest kind fields
    exact AssemblyConcrete.Apply.atom kind fields
  next =>
    intro st symbol arguments environment p rest x y kind fields objectFields
    exact AssemblyConcrete.Apply.car kind fields objectFields
  next =>
    intro st symbol arguments environment p rest x y kind fields objectFields
    exact AssemblyConcrete.Apply.cdr kind fields objectFields
  next =>
    intro st out symbol arguments environment p rest result events tree kind fields primitive
    exact AssemblyConcrete.Apply.read kind fields primitive.1
  next =>
    intro st out symbol arguments environment p rest result events observations kind fields primitive
    exact AssemblyConcrete.Apply.print kind fields primitive.1
))

theorem eval_language_erases {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {st out : RuntimeEvalState} {expression environment result : Ptr} {events : List BiosEvent} {observations : List Lisp.IoEvent}
    (run : Eval readerContext printContext st expression environment out result events observations) :
    AssemblyConcrete.Eval readerContext printContext st expression environment out result events := by
  refine Eval.rec
    (motive_1:=fun st expression environment out result events _observations _ => AssemblyConcrete.Eval readerContext printContext st expression environment out result events)
    (motive_2:=fun st arguments environment out result events _observations _ => AssemblyConcrete.Evlis readerContext printContext st arguments environment out result events)
    (motive_3:=fun st clauses environment out result events _observations _ => AssemblyConcrete.Evcon readerContext printContext st clauses environment out result events)
    (motive_4:=fun st function arguments environment out result events _observations _ => AssemblyConcrete.Apply readerContext printContext st function arguments environment out result events)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  language_8086_erase_branches

theorem evlis_language_erases {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {st out : RuntimeEvalState} {arguments environment result : Ptr} {events : List BiosEvent} {observations : List Lisp.IoEvent}
    (run : Evlis readerContext printContext st arguments environment out result events observations) :
    AssemblyConcrete.Evlis readerContext printContext st arguments environment out result events := by
  refine Evlis.rec
    (motive_1:=fun st expression environment out result events _observations _ => AssemblyConcrete.Eval readerContext printContext st expression environment out result events)
    (motive_2:=fun st arguments environment out result events _observations _ => AssemblyConcrete.Evlis readerContext printContext st arguments environment out result events)
    (motive_3:=fun st clauses environment out result events _observations _ => AssemblyConcrete.Evcon readerContext printContext st clauses environment out result events)
    (motive_4:=fun st function arguments environment out result events _observations _ => AssemblyConcrete.Apply readerContext printContext st function arguments environment out result events)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  language_8086_erase_branches

theorem evcon_language_erases {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {st out : RuntimeEvalState} {clauses environment result : Ptr} {events : List BiosEvent} {observations : List Lisp.IoEvent}
    (run : Evcon readerContext printContext st clauses environment out result events observations) :
    AssemblyConcrete.Evcon readerContext printContext st clauses environment out result events := by
  refine Evcon.rec
    (motive_1:=fun st expression environment out result events _observations _ => AssemblyConcrete.Eval readerContext printContext st expression environment out result events)
    (motive_2:=fun st arguments environment out result events _observations _ => AssemblyConcrete.Evlis readerContext printContext st arguments environment out result events)
    (motive_3:=fun st clauses environment out result events _observations _ => AssemblyConcrete.Evcon readerContext printContext st clauses environment out result events)
    (motive_4:=fun st function arguments environment out result events _observations _ => AssemblyConcrete.Apply readerContext printContext st function arguments environment out result events)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  language_8086_erase_branches

theorem apply_language_erases {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {st out : RuntimeEvalState} {function arguments environment result : Ptr} {events : List BiosEvent} {observations : List Lisp.IoEvent}
    (run : Apply readerContext printContext st function arguments environment out result events observations) :
    AssemblyConcrete.Apply readerContext printContext st function arguments environment out result events := by
  refine Apply.rec
    (motive_1:=fun st expression environment out result events _observations _ => AssemblyConcrete.Eval readerContext printContext st expression environment out result events)
    (motive_2:=fun st arguments environment out result events _observations _ => AssemblyConcrete.Evlis readerContext printContext st arguments environment out result events)
    (motive_3:=fun st clauses environment out result events _observations _ => AssemblyConcrete.Evcon readerContext printContext st clauses environment out result events)
    (motive_4:=fun st function arguments environment out result events _observations _ => AssemblyConcrete.Apply readerContext printContext st function arguments environment out result events)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  language_8086_erase_branches
end SlispCompiler.Correctness.Language8086
#print axioms SlispCompiler.Correctness.Language8086.eval_language_erases
#print axioms SlispCompiler.Correctness.Language8086.evlis_language_erases
#print axioms SlispCompiler.Correctness.Language8086.evcon_language_erases
#print axioms SlispCompiler.Correctness.Language8086.apply_language_erases
