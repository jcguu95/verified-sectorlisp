import SectorLisp.AssemblyConcreteEval
import SectorLisp.AssemblyReadHeap

namespace SectorLisp.AssemblyConcrete

open X86

set_option maxRecDepth 16384
set_option maxHeartbeats 40000000

/-- Full finite READ, including nested lists, preserves the evaluator's partial
atomic-field domain. New name records do not fabricate additional typed fields. -/
theorem read_effect_atomic_fields {context : AssemblyReader.ReaderContext}
    {st out : RuntimeEvalState} {arguments first environment result : Ptr} {events : List BiosEvent}
    (effect : ReadEffect context st arguments first environment out result events) :
    out.eval.atomicFields=st.eval.atomicFields := by
  cases effect with
  | realized fetched read =>
    exact (AssemblyReader.read_heap_frame read).2.2

/-- Concrete PRINT preserves atomic fields by its actual PrintBuiltin semantic
frame, independently of the returned raw AX pointer or appended tty history. -/
theorem print_effect_atomic_fields {context : AssemblyPrinter.PrintContext}
    {st out : RuntimeEvalState} {arguments first environment result : Ptr} {events : List BiosEvent}
    (effect : PrintEffect context st arguments first environment out result events) :
    out.eval.atomicFields=st.eval.atomicFields := by
  cases effect with
  | realized printed =>
    exact (AssemblyPrinter.print_builtin_frame printed).2.1

macro "concrete_atomic_frame_branches" : tactic => `(tactic| (
  next =>
    intro st environment
    exact rfl
  next =>
    intro st symbol environment result nonNil lookup
    exact rfl
  next =>
    intro st address arguments environment value rest expressionCell argumentCell
    exact rfl
  next =>
    intro st out address clauses environment result events expressionCell conditional conditionalIH
    exact conditionalIH
  next =>
    intro st st1 st2 address function arguments environment values result firstEvents secondEvents heap next root
      expressionCell notQuote notCond sequenced applied collected sequencedIH appliedIH
    exact appliedIH.trans sequencedIH
  next =>
    intro st environment
    exact rfl
  next =>
    intro st st1 st2 arguments expression savedTail environment value values firstEvents secondEvents
      nonNil fields evaluated remaining evaluatedIH remainingIH
    exact remainingIH.trans evaluatedIH
  next =>
    intro st st1 st2 clauses clause rest test payload environment predicate currentClause currentRest ignored
      bodyTail body bodyRest result firstEvents secondEvents clausesCell testCell tested positive
      currentCell currentFields bodyFields chosen testedIH chosenIH
    exact chosenIH.trans testedIH
  next =>
    intro st st1 st2 clauses clause rest test payload environment ignored tail result firstEvents secondEvents
      clausesCell testCell tested currentCell remaining testedIH remainingIH
    exact remainingIH.trans testedIH
  next =>
    intro st data out address arguments environment tag functionTail parameters savedBodyTail ignored bodyTail body rest
      extended result events functionCell parameterCell paired currentTail currentBody evaluated evaluatedIH
    exact evaluatedIH
  next =>
    intro st out symbol arguments environment function result events kind lookup applied appliedIH
    exact appliedIH
  next =>
    intro st symbol arguments environment p tail q rest kind fields tailFields
    exact rfl
  next =>
    intro st symbol arguments environment p tail q rest kind fields tailFields
    exact rfl
  next =>
    intro st symbol arguments environment p rest kind fields
    exact rfl
  next =>
    intro st symbol arguments environment p rest x y kind fields objectFields
    exact rfl
  next =>
    intro st symbol arguments environment p rest x y kind fields objectFields
    exact rfl
  next =>
    intro st out symbol arguments environment p rest result events kind fields primitive
    exact read_effect_atomic_fields primitive
  next =>
    intro st out symbol arguments environment p rest result events kind fields primitive
    exact print_effect_atomic_fields primitive
))


/-- Every case of the complete concrete mutual semantics preserves the
partial atomic-field map. READ/PRINT are discharged by their finite semantics;
this is not an assumed primitive effect law or machine execution premise. -/
theorem eval_atomic_fields {readerContext : AssemblyReader.ReaderContext}
    {printContext : AssemblyPrinter.PrintContext} {st out : RuntimeEvalState}
    {expression environment result : Ptr} {events : List BiosEvent}
    (run : Eval readerContext printContext st expression environment out result events) :
    out.eval.atomicFields=st.eval.atomicFields := by
  refine Eval.rec
    (motive_1 := fun st expression environment out result events _ => out.eval.atomicFields=st.eval.atomicFields)
    (motive_2 := fun st arguments environment out result events _ => out.eval.atomicFields=st.eval.atomicFields)
    (motive_3 := fun st clauses environment out result events _ => out.eval.atomicFields=st.eval.atomicFields)
    (motive_4 := fun st function arguments environment out result events _ => out.eval.atomicFields=st.eval.atomicFields)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  concrete_atomic_frame_branches

/-- Every case of the complete concrete mutual semantics preserves the
partial atomic-field map. READ/PRINT are discharged by their finite semantics;
this is not an assumed primitive effect law or machine execution premise. -/
theorem evlis_atomic_fields {readerContext : AssemblyReader.ReaderContext}
    {printContext : AssemblyPrinter.PrintContext} {st out : RuntimeEvalState}
    {arguments environment result : Ptr} {events : List BiosEvent}
    (run : Evlis readerContext printContext st arguments environment out result events) :
    out.eval.atomicFields=st.eval.atomicFields := by
  refine Evlis.rec
    (motive_1 := fun st expression environment out result events _ => out.eval.atomicFields=st.eval.atomicFields)
    (motive_2 := fun st arguments environment out result events _ => out.eval.atomicFields=st.eval.atomicFields)
    (motive_3 := fun st clauses environment out result events _ => out.eval.atomicFields=st.eval.atomicFields)
    (motive_4 := fun st function arguments environment out result events _ => out.eval.atomicFields=st.eval.atomicFields)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  concrete_atomic_frame_branches

/-- Every case of the complete concrete mutual semantics preserves the
partial atomic-field map. READ/PRINT are discharged by their finite semantics;
this is not an assumed primitive effect law or machine execution premise. -/
theorem evcon_atomic_fields {readerContext : AssemblyReader.ReaderContext}
    {printContext : AssemblyPrinter.PrintContext} {st out : RuntimeEvalState}
    {clauses environment result : Ptr} {events : List BiosEvent}
    (run : Evcon readerContext printContext st clauses environment out result events) :
    out.eval.atomicFields=st.eval.atomicFields := by
  refine Evcon.rec
    (motive_1 := fun st expression environment out result events _ => out.eval.atomicFields=st.eval.atomicFields)
    (motive_2 := fun st arguments environment out result events _ => out.eval.atomicFields=st.eval.atomicFields)
    (motive_3 := fun st clauses environment out result events _ => out.eval.atomicFields=st.eval.atomicFields)
    (motive_4 := fun st function arguments environment out result events _ => out.eval.atomicFields=st.eval.atomicFields)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  concrete_atomic_frame_branches

/-- Every case of the complete concrete mutual semantics preserves the
partial atomic-field map. READ/PRINT are discharged by their finite semantics;
this is not an assumed primitive effect law or machine execution premise. -/
theorem apply_atomic_fields {readerContext : AssemblyReader.ReaderContext}
    {printContext : AssemblyPrinter.PrintContext} {st out : RuntimeEvalState}
    {function arguments environment result : Ptr} {events : List BiosEvent}
    (run : Apply readerContext printContext st function arguments environment out result events) :
    out.eval.atomicFields=st.eval.atomicFields := by
  refine Apply.rec
    (motive_1 := fun st expression environment out result events _ => out.eval.atomicFields=st.eval.atomicFields)
    (motive_2 := fun st arguments environment out result events _ => out.eval.atomicFields=st.eval.atomicFields)
    (motive_3 := fun st clauses environment out result events _ => out.eval.atomicFields=st.eval.atomicFields)
    (motive_4 := fun st function arguments environment out result events _ => out.eval.atomicFields=st.eval.atomicFields)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  concrete_atomic_frame_branches

/-- Initial atomic-field stack separation therefore also holds after a
complete concrete Eval. This transports a logical resource bound; the child
machine execution and its full runtime/spare post remain separate obligations. -/
theorem eval_atomic_stack_floor {readerContext : AssemblyReader.ReaderContext}
    {printContext : AssemblyPrinter.PrintContext} {st out : RuntimeEvalState}
    {expression environment result : Ptr} {events : List BiosEvent} {cutoff : Nat}
    (run : Eval readerContext printContext st expression environment out result events)
    (initial : ∀ symbol car cdr, st.eval.atomicFields symbol=some (car,cdr) → symbol+3<cutoff) :
    ∀ symbol car cdr, out.eval.atomicFields symbol=some (car,cdr) → symbol+3<cutoff := by
  intro symbol car cdr defined
  rw [eval_atomic_fields run] at defined
  exact initial symbol car cdr defined

end SectorLisp.AssemblyConcrete

#print axioms SectorLisp.AssemblyConcrete.read_effect_atomic_fields
#print axioms SectorLisp.AssemblyConcrete.print_effect_atomic_fields
#print axioms SectorLisp.AssemblyConcrete.eval_atomic_fields
#print axioms SectorLisp.AssemblyConcrete.evlis_atomic_fields
#print axioms SectorLisp.AssemblyConcrete.evcon_atomic_fields
#print axioms SectorLisp.AssemblyConcrete.apply_atomic_fields
#print axioms SectorLisp.AssemblyConcrete.eval_atomic_stack_floor
