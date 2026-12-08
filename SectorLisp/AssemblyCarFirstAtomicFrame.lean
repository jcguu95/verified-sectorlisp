import SectorLisp.AssemblyCarFirstEval

namespace SectorLisp.AssemblyLisp

/-- Independent concrete READ/PRINT frame obligation for the partial atomic
field view. This is not a returned value, heap-validity or machine-run oracle.
It must be established from the concrete primitives before full conformance. -/
structure PrimitiveAtomicFrameLaw (effects : PrimitiveEffects) : Prop where
  read : ∀ {st out : EvalState} {arguments first environment result : Ptr} {events : List X86.BiosEvent},
    effects.read st arguments first environment out result events → out.atomicFields=st.atomicFields
  print : ∀ {st out : EvalState} {arguments first environment result : Ptr} {events : List X86.BiosEvent},
    effects.print st arguments first environment out result events → out.atomicFields=st.atomicFields

namespace CarFirst

set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

macro "car_first_atomic_frame_branches" laws:term : tactic => `(tactic| (
  next =>
    intro st environment
    rfl
  next =>
    intro st symbol environment result nonNil lookup
    rfl
  next =>
    intro st address arguments environment value rest expressionCell argumentCell
    rfl
  next =>
    intro st out address clauses environment result events expressionCell conditional conditionalIH
    exact conditionalIH
  next =>
    intro st st1 st2 address function arguments environment values result firstEvents secondEvents heap next root
      expressionCell notQuote notCond sequenced applied collected sequencedIH appliedIH
    change st2.atomicFields=st.atomicFields
    exact appliedIH.trans sequencedIH
  next =>
    intro st environment
    rfl
  next =>
    intro st st1 st2 arguments expression savedTail environment value values firstEvents secondEvents
      nonNil fields evaluated remaining evaluatedIH remainingIH
    change st2.atomicFields=st.atomicFields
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
    rfl
  next =>
    intro st symbol arguments environment p tail q rest kind fields tailFields
    rfl
  next =>
    intro st symbol arguments environment p rest kind fields
    rfl
  next =>
    intro st symbol arguments environment p rest x y kind fields objectFields
    rfl
  next =>
    intro st symbol arguments environment p rest x y kind fields objectFields
    rfl
  next =>
    intro st out symbol arguments environment p rest result events kind fields primitive
    exact PrimitiveAtomicFrameLaw.read $laws primitive
  next =>
    intro st out symbol arguments environment p rest result events kind fields primitive
    exact PrimitiveAtomicFrameLaw.print $laws primitive
))

/-- All structural evaluator operations retain the exact partial atomic view;
only concrete primitive frame laws are assumed. -/
theorem eval_atomic_fields {effects : PrimitiveEffects} (laws : PrimitiveAtomicFrameLaw effects)
    {st out : EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    (run : Eval effects st expression environment out result events) : out.atomicFields=st.atomicFields := by
  refine Eval.rec
    (motive_1 := fun st _ _ out _ _ _ => out.atomicFields=st.atomicFields)
    (motive_2 := fun st _ _ out _ _ _ => out.atomicFields=st.atomicFields)
    (motive_3 := fun st _ _ out _ _ _ => out.atomicFields=st.atomicFields)
    (motive_4 := fun st _ _ _ out _ _ _ => out.atomicFields=st.atomicFields)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  car_first_atomic_frame_branches laws

theorem evlis_atomic_fields {effects : PrimitiveEffects} (laws : PrimitiveAtomicFrameLaw effects)
    {st out : EvalState} {arguments environment result : Ptr} {events : List X86.BiosEvent}
    (run : Evlis effects st arguments environment out result events) : out.atomicFields=st.atomicFields := by
  refine Evlis.rec
    (motive_1 := fun st _ _ out _ _ _ => out.atomicFields=st.atomicFields)
    (motive_2 := fun st _ _ out _ _ _ => out.atomicFields=st.atomicFields)
    (motive_3 := fun st _ _ out _ _ _ => out.atomicFields=st.atomicFields)
    (motive_4 := fun st _ _ _ out _ _ _ => out.atomicFields=st.atomicFields)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  car_first_atomic_frame_branches laws

theorem evcon_atomic_fields {effects : PrimitiveEffects} (laws : PrimitiveAtomicFrameLaw effects)
    {st out : EvalState} {clauses environment result : Ptr} {events : List X86.BiosEvent}
    (run : Evcon effects st clauses environment out result events) : out.atomicFields=st.atomicFields := by
  refine Evcon.rec
    (motive_1 := fun st _ _ out _ _ _ => out.atomicFields=st.atomicFields)
    (motive_2 := fun st _ _ out _ _ _ => out.atomicFields=st.atomicFields)
    (motive_3 := fun st _ _ out _ _ _ => out.atomicFields=st.atomicFields)
    (motive_4 := fun st _ _ _ out _ _ _ => out.atomicFields=st.atomicFields)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  car_first_atomic_frame_branches laws

theorem apply_atomic_fields {effects : PrimitiveEffects} (laws : PrimitiveAtomicFrameLaw effects)
    {st out : EvalState} {function arguments environment result : Ptr} {events : List X86.BiosEvent}
    (run : Apply effects st function arguments environment out result events) : out.atomicFields=st.atomicFields := by
  refine Apply.rec
    (motive_1 := fun st _ _ out _ _ _ => out.atomicFields=st.atomicFields)
    (motive_2 := fun st _ _ out _ _ _ => out.atomicFields=st.atomicFields)
    (motive_3 := fun st _ _ out _ _ _ => out.atomicFields=st.atomicFields)
    (motive_4 := fun st _ _ _ out _ _ _ => out.atomicFields=st.atomicFields)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  car_first_atomic_frame_branches laws

/-- Original symbol-domain/offset conditions can be reused after both child
calls; their view equality is derived from the semantic child derivations. -/
theorem application_atomic_fields {effects : PrimitiveEffects} (laws : PrimitiveAtomicFrameLaw effects)
    {input middle current : EvalState} {arguments environment values function result : Ptr}
    {firstEvents secondEvents : List X86.BiosEvent}
    (sequenced : Evlis effects input arguments environment middle values firstEvents)
    (applied : Apply effects middle function values environment current result secondEvents) :
    middle.atomicFields=input.atomicFields ∧ current.atomicFields=input.atomicFields := by
  have first := evlis_atomic_fields laws sequenced
  exact ⟨first,(apply_atomic_fields laws applied).trans first⟩

end CarFirst
end SectorLisp.AssemblyLisp

#print axioms SectorLisp.AssemblyLisp.CarFirst.eval_atomic_fields
#print axioms SectorLisp.AssemblyLisp.CarFirst.evlis_atomic_fields
#print axioms SectorLisp.AssemblyLisp.CarFirst.evcon_atomic_fields
#print axioms SectorLisp.AssemblyLisp.CarFirst.apply_atomic_fields
#print axioms SectorLisp.AssemblyLisp.CarFirst.application_atomic_fields
