import SlispCompiler.Correctness.FullImageLanguagePrimitiveEffects
import SectorLisp.AssemblyConcreteEval
set_option autoImplicit false
namespace SlispCompiler.Correctness.Language8086
open SectorLisp SectorLisp.X86 SectorLisp.AssemblyConcrete
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
/- Add language object observations to the exact existing 8086 profile.
   Source operations, pointer identity, GC order and BIOS traces stay explicit.
   No machine endpoint/history or correctness family is a constructor premise.
   Aided by Muse Spark and Codex. -/
mutual
  /-- Structural semantics of the fixed assembly. Only the ordinary
  application path performs the outer collection. NIL is a direct return;
  COND is a tail transfer and does not insert the C profile's extra GC. -/
  inductive Eval (readerContext : AssemblyReader.ReaderContext) (printContext : AssemblyPrinter.PrintContext) :
      RuntimeEvalState → Ptr → Ptr → RuntimeEvalState → Ptr → List X86.BiosEvent → List Lisp.IoEvent → Prop where
    | nil (st environment) : Eval readerContext printContext st (.atom 0) environment st (.atom 0) [] []
    | symbol {st symbol environment result} : symbol ≠ 0 →
        AssemblyLisp.Assoc st.eval.data.heap (.atom symbol) environment result →
        Eval readerContext printContext st (.atom symbol) environment st result [] []
    | quoted {st address arguments environment value rest} :
        AssemblyLisp.fetch st.eval (.cell address) = some (.atom 12,arguments) →
        AssemblyLisp.fetch st.eval arguments = some (value,rest) →
        Eval readerContext printContext st (.cell address) environment st value [] []
    | conditional {st out address clauses environment result events observations} :
        AssemblyLisp.fetch st.eval (.cell address) = some (.atom 18,clauses) →
        Evcon readerContext printContext st clauses environment out result events observations →
        Eval readerContext printContext st (.cell address) environment out result events observations
    | application {st st1 st2 address function arguments environment values result
        firstEvents secondEvents firstObservations secondObservations heap next root} :
        AssemblyLisp.fetch st.eval (.cell address) = some (function,arguments) →
        function ≠ .atom 12 → function ≠ .atom 18 →
        Evlis readerContext printContext st arguments environment st1 values firstEvents firstObservations →
        Apply readerContext printContext st1 function values environment st2 result secondEvents secondObservations →
        AssemblyLisp.CarFirstHeapCollect st.eval.data.next st2.eval.data.heap st2.eval.data.next result heap next root →
        Eval readerContext printContext st (.cell address) environment (runtimeCollect st2 heap next) root
          (firstEvents++secondEvents) (firstObservations++secondObservations)

  /-- The original argument tail is saved before Eval and reused afterwards;
  this relation does not refetch that tail from the post-Eval heap. -/
  inductive Evlis (readerContext : AssemblyReader.ReaderContext) (printContext : AssemblyPrinter.PrintContext) :
      RuntimeEvalState → Ptr → Ptr → RuntimeEvalState → Ptr → List X86.BiosEvent → List Lisp.IoEvent → Prop where
    | nil (st environment) : Evlis readerContext printContext st (.atom 0) environment st (.atom 0) [] []
    | cons {st st1 st2 arguments expression savedTail environment value values ev1 ev2 observations1 observations2} :
        arguments ≠ .atom 0 →
        AssemblyLisp.fetch st.eval arguments = some (expression,savedTail) →
        Eval readerContext printContext st expression environment st1 value ev1 observations1 →
        Evlis readerContext printContext st1 savedTail environment st2 values ev2 observations2 →
        Evlis readerContext printContext st arguments environment (runtimeAlloc st2 value values)
          (.cell st2.eval.data.next) (ev1++ev2) (observations1++observations2)

  /-- Evcon saves the clause-list pointer. After predicate Eval, both the
  selected clause pointer and skipped tail are actual reads of the current
  heap. The selected body is then evaluated by a tail transfer. -/
  inductive Evcon (readerContext : AssemblyReader.ReaderContext) (printContext : AssemblyPrinter.PrintContext) :
      RuntimeEvalState → Ptr → Ptr → RuntimeEvalState → Ptr → List X86.BiosEvent → List Lisp.IoEvent → Prop where
    | selected {st st1 st2 clauses clause rest test payload environment predicate
        currentClause currentRest ignored bodyTail body bodyRest result ev1 ev2 observations1 observations2} :
        AssemblyLisp.fetch st.eval clauses = some (clause,rest) → AssemblyLisp.fetch st.eval clause = some (test,payload) →
        Eval readerContext printContext st test environment st1 predicate ev1 observations1 → predicate ≠ .atom 0 →
        AssemblyLisp.fetch st1.eval clauses = some (currentClause,currentRest) →
        AssemblyLisp.fetch st1.eval currentClause = some (ignored,bodyTail) →
        AssemblyLisp.fetch st1.eval bodyTail = some (body,bodyRest) →
        Eval readerContext printContext st1 body environment st2 result ev2 observations2 →
        Evcon readerContext printContext st clauses environment st2 result (ev1++ev2) (observations1++observations2)
    | skipped {st st1 st2 clauses clause rest test payload environment ignored tail result ev1 ev2 observations1 observations2} :
        AssemblyLisp.fetch st.eval clauses = some (clause,rest) → AssemblyLisp.fetch st.eval clause = some (test,payload) →
        Eval readerContext printContext st test environment st1 (.atom 0) ev1 observations1 →
        AssemblyLisp.fetch st1.eval clauses = some (ignored,tail) →
        Evcon readerContext printContext st1 tail environment st2 result ev2 observations2 →
        Evcon readerContext printContext st clauses environment st2 result (ev1++ev2) (observations1++observations2)

  inductive Apply (readerContext : AssemblyReader.ReaderContext) (printContext : AssemblyPrinter.PrintContext) :
      RuntimeEvalState → Ptr → Ptr → Ptr → RuntimeEvalState → Ptr → List X86.BiosEvent → List Lisp.IoEvent → Prop where
    | anonymous {st st1 st2 address arguments environment tag functionTail parameters savedBodyTail
        ignored bodyTail body rest extended result events observations} :
        AssemblyLisp.fetch st.eval (.cell address) = some (tag,functionTail) →
        AssemblyLisp.fetch st.eval functionTail = some (parameters,savedBodyTail) →
        AssemblyLisp.Pairlis st.eval.data parameters arguments environment st1 extended →
        AssemblyLisp.fetch (runtimePairlis st st1).eval functionTail = some (ignored,bodyTail) →
        AssemblyLisp.fetch (runtimePairlis st st1).eval bodyTail = some (body,rest) →
        Eval readerContext printContext (runtimePairlis st st1) body extended st2 result events observations →
        Apply readerContext printContext st (.cell address) arguments environment st2 result events observations
    | resolve {st out symbol arguments environment function result events observations} :
        AssemblyLisp.builtinKind symbol = .resolve → AssemblyLisp.Assoc st.eval.data.heap (.atom symbol) environment function →
        Apply readerContext printContext st function arguments environment out result events observations →
        Apply readerContext printContext st (.atom symbol) arguments environment out result events observations
    | eq {st symbol arguments environment p tail q rest} : AssemblyLisp.builtinKind symbol = .eq →
        AssemblyLisp.fetch st.eval arguments = some (p,tail) → AssemblyLisp.fetch st.eval tail = some (q,rest) →
        Apply readerContext printContext st (.atom symbol) arguments environment st (AssemblyLisp.eqResult p q) [] []
    | cons {st symbol arguments environment p tail q rest} : AssemblyLisp.builtinKind symbol = .cons →
        AssemblyLisp.fetch st.eval arguments = some (p,tail) → AssemblyLisp.fetch st.eval tail = some (q,rest) →
        Apply readerContext printContext st (.atom symbol) arguments environment (runtimeAlloc st p q) (.cell st.eval.data.next) [] []
    | atom {st symbol arguments environment p rest} : AssemblyLisp.builtinKind symbol = .atom →
        AssemblyLisp.fetch st.eval arguments = some (p,rest) →
        Apply readerContext printContext st (.atom symbol) arguments environment st (AssemblyLisp.atomResult p) [] []
    | car {st symbol arguments environment p rest x y} : AssemblyLisp.builtinKind symbol = .car →
        AssemblyLisp.fetch st.eval arguments = some (p,rest) → AssemblyLisp.fetch st.eval p = some (x,y) →
        Apply readerContext printContext st (.atom symbol) arguments environment st x [] []
    | cdr {st symbol arguments environment p rest x y} : AssemblyLisp.builtinKind symbol = .cdr →
        AssemblyLisp.fetch st.eval arguments = some (p,rest) → AssemblyLisp.fetch st.eval p = some (x,y) →
        Apply readerContext printContext st (.atom symbol) arguments environment st y [] []
    | read {st out symbol arguments environment p rest result events tree} :
        AssemblyLisp.builtinKind symbol = .read → AssemblyLisp.fetch st.eval arguments = some (p,rest) →
        ReadLanguageEffect readerContext st arguments p environment out result events tree →
        Apply readerContext printContext st (.atom symbol) arguments environment out result events [.readObject tree]
    | print {st out symbol arguments environment p rest result events observations} :
        AssemblyLisp.builtinKind symbol = .print → AssemblyLisp.fetch st.eval arguments = some (p,rest) →
        PrintLanguageEffect printContext st arguments p environment out result events observations →
        Apply readerContext printContext st (.atom symbol) arguments environment out result events observations
end

macro "language_8086_lift_branches" : tactic => `(tactic| (
  next =>
    intro st environment
    exact ⟨[],Eval.nil st environment⟩
  next =>
    intro st symbol environment result nonNil lookup
    exact ⟨[],Eval.symbol nonNil lookup⟩
  next =>
    intro st address arguments environment value rest expressionCell argumentCell
    exact ⟨[],Eval.quoted expressionCell argumentCell⟩
  next =>
    intro st out address clauses environment result events expressionCell conditional conditionalIH
    obtain ⟨observations,child⟩ := conditionalIH
    exact ⟨observations,Eval.conditional expressionCell child⟩
  next =>
    intro st st1 st2 address function arguments environment values result firstEvents secondEvents heap next root
      expressionCell notQuote notCond sequenced applied collected sequencedIH appliedIH
    obtain ⟨firstObservations,first⟩ := sequencedIH
    obtain ⟨secondObservations,second⟩ := appliedIH
    exact ⟨firstObservations++secondObservations,Eval.application expressionCell notQuote notCond first second collected⟩
  next =>
    intro st environment
    exact ⟨[],Evlis.nil st environment⟩
  next =>
    intro st st1 st2 arguments expression savedTail environment value values firstEvents secondEvents
      nonNil fields evaluated remaining evaluatedIH remainingIH
    obtain ⟨firstObservations,first⟩ := evaluatedIH
    obtain ⟨secondObservations,second⟩ := remainingIH
    exact ⟨firstObservations++secondObservations,Evlis.cons nonNil fields first second⟩
  next =>
    intro st st1 st2 clauses clause rest test payload environment predicate currentClause currentRest ignored
      bodyTail body bodyRest result firstEvents secondEvents clausesCell testCell tested positive
      currentCell currentFields bodyFields chosen testedIH chosenIH
    obtain ⟨firstObservations,first⟩ := testedIH
    obtain ⟨secondObservations,second⟩ := chosenIH
    exact ⟨firstObservations++secondObservations,Evcon.selected clausesCell testCell first positive currentCell currentFields bodyFields second⟩
  next =>
    intro st st1 st2 clauses clause rest test payload environment ignored tail result firstEvents secondEvents
      clausesCell testCell tested currentCell remaining testedIH remainingIH
    obtain ⟨firstObservations,first⟩ := testedIH
    obtain ⟨secondObservations,second⟩ := remainingIH
    exact ⟨firstObservations++secondObservations,Evcon.skipped clausesCell testCell first currentCell second⟩
  next =>
    intro st data out address arguments environment tag functionTail parameters savedBodyTail ignored bodyTail body rest
      extended result events functionCell parameterCell paired currentTail currentBody evaluated evaluatedIH
    obtain ⟨observations,child⟩ := evaluatedIH
    exact ⟨observations,Apply.anonymous functionCell parameterCell paired currentTail currentBody child⟩
  next =>
    intro st out symbol arguments environment function result events kind lookup applied appliedIH
    obtain ⟨observations,child⟩ := appliedIH
    exact ⟨observations,Apply.resolve kind lookup child⟩
  next =>
    intro st symbol arguments environment p tail q rest kind fields tailFields
    exact ⟨[],Apply.eq kind fields tailFields⟩
  next =>
    intro st symbol arguments environment p tail q rest kind fields tailFields
    exact ⟨[],Apply.cons kind fields tailFields⟩
  next =>
    intro st symbol arguments environment p rest kind fields
    exact ⟨[],Apply.atom kind fields⟩
  next =>
    intro st symbol arguments environment p rest x y kind fields objectFields
    exact ⟨[],Apply.car kind fields objectFields⟩
  next =>
    intro st symbol arguments environment p rest x y kind fields objectFields
    exact ⟨[],Apply.cdr kind fields objectFields⟩
  next =>
    intro st out symbol arguments environment p rest result events kind fields primitive
    obtain ⟨tree,language⟩ := fullImage_read_effect_language primitive
    exact ⟨[.readObject tree],Apply.read kind fields language⟩
  next =>
    intro st out symbol arguments environment p rest result events kind fields primitive
    obtain ⟨observations,language⟩ := fullImage_print_effect_language primitive
    exact ⟨observations,Apply.print kind fields language⟩
))

theorem eval_language_observations {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {st out : RuntimeEvalState} {expression environment result : Ptr} {events : List BiosEvent}
    (run : AssemblyConcrete.Eval readerContext printContext st expression environment out result events) :
    ∃ observations,Eval readerContext printContext st expression environment out result events observations := by
  refine AssemblyConcrete.Eval.rec
    (motive_1:=fun st expression environment out result events _ => ∃ observations,Eval readerContext printContext st expression environment out result events observations)
    (motive_2:=fun st arguments environment out result events _ => ∃ observations,Evlis readerContext printContext st arguments environment out result events observations)
    (motive_3:=fun st clauses environment out result events _ => ∃ observations,Evcon readerContext printContext st clauses environment out result events observations)
    (motive_4:=fun st function arguments environment out result events _ => ∃ observations,Apply readerContext printContext st function arguments environment out result events observations)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  language_8086_lift_branches

theorem evlis_language_observations {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {st out : RuntimeEvalState} {arguments environment result : Ptr} {events : List BiosEvent}
    (run : AssemblyConcrete.Evlis readerContext printContext st arguments environment out result events) :
    ∃ observations,Evlis readerContext printContext st arguments environment out result events observations := by
  refine AssemblyConcrete.Evlis.rec
    (motive_1:=fun st expression environment out result events _ => ∃ observations,Eval readerContext printContext st expression environment out result events observations)
    (motive_2:=fun st arguments environment out result events _ => ∃ observations,Evlis readerContext printContext st arguments environment out result events observations)
    (motive_3:=fun st clauses environment out result events _ => ∃ observations,Evcon readerContext printContext st clauses environment out result events observations)
    (motive_4:=fun st function arguments environment out result events _ => ∃ observations,Apply readerContext printContext st function arguments environment out result events observations)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  language_8086_lift_branches

theorem evcon_language_observations {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {st out : RuntimeEvalState} {clauses environment result : Ptr} {events : List BiosEvent}
    (run : AssemblyConcrete.Evcon readerContext printContext st clauses environment out result events) :
    ∃ observations,Evcon readerContext printContext st clauses environment out result events observations := by
  refine AssemblyConcrete.Evcon.rec
    (motive_1:=fun st expression environment out result events _ => ∃ observations,Eval readerContext printContext st expression environment out result events observations)
    (motive_2:=fun st arguments environment out result events _ => ∃ observations,Evlis readerContext printContext st arguments environment out result events observations)
    (motive_3:=fun st clauses environment out result events _ => ∃ observations,Evcon readerContext printContext st clauses environment out result events observations)
    (motive_4:=fun st function arguments environment out result events _ => ∃ observations,Apply readerContext printContext st function arguments environment out result events observations)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  language_8086_lift_branches

theorem apply_language_observations {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {st out : RuntimeEvalState} {function arguments environment result : Ptr} {events : List BiosEvent}
    (run : AssemblyConcrete.Apply readerContext printContext st function arguments environment out result events) :
    ∃ observations,Apply readerContext printContext st function arguments environment out result events observations := by
  refine AssemblyConcrete.Apply.rec
    (motive_1:=fun st expression environment out result events _ => ∃ observations,Eval readerContext printContext st expression environment out result events observations)
    (motive_2:=fun st arguments environment out result events _ => ∃ observations,Evlis readerContext printContext st arguments environment out result events observations)
    (motive_3:=fun st clauses environment out result events _ => ∃ observations,Evcon readerContext printContext st clauses environment out result events observations)
    (motive_4:=fun st function arguments environment out result events _ => ∃ observations,Apply readerContext printContext st function arguments environment out result events observations)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  language_8086_lift_branches
end SlispCompiler.Correctness.Language8086
#print axioms SlispCompiler.Correctness.Language8086.eval_language_observations
#print axioms SlispCompiler.Correctness.Language8086.evlis_language_observations
#print axioms SlispCompiler.Correctness.Language8086.evcon_language_observations
#print axioms SlispCompiler.Correctness.Language8086.apply_language_observations
