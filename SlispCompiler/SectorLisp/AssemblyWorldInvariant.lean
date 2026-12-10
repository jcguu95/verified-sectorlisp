import SectorLisp.AssemblyEval
import SectorLisp.X86.BiosExecution

namespace SectorLisp.AssemblyLisp

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

/-- Required event/world law for the concrete primitive implementations.
This interface alone proves neither reader/printer behavior nor firmware ABI.
Events are actual processed-key/teletype requests, not physical glyphs. -/
structure PrimitiveWorldLaw (effects : PrimitiveEffects) : Prop where
  read : ∀ {st out : EvalState} {arguments first environment result : Ptr} {events : List X86.BiosEvent},
    effects.read st arguments first environment out result events →
    X86.observeBiosEvents st.world events = some out.world
  print : ∀ {st out : EvalState} {arguments first environment result : Ptr} {events : List X86.BiosEvent},
    effects.print st arguments first environment out result events →
    X86.observeBiosEvents st.world events = some out.world

/-- Successful event folds compose at the actual intermediate world, including
keyboard availability. No key is invented when the input queue is empty. -/
theorem observed_bios_events_append {world middle out : X86.BiosWorld}
    {first second : List X86.BiosEvent}
    (left : X86.observeBiosEvents world first = some middle)
    (right : X86.observeBiosEvents middle second = some out) :
    X86.observeBiosEvents world (first++second) = some out := by
  induction first generalizing world middle with
  | nil =>
    change some world = some middle at left
    have same := Option.some.inj left
    simpa only [List.nil_append,same] using right
  | cons event events ih =>
    cases step : X86.observeBiosEvent world event with
    | none => simp [X86.observeBiosEvents,step] at left
    | some nextWorld =>
      have tail : X86.observeBiosEvents nextWorld events = some middle := by
        simpa [X86.observeBiosEvents,step] using left
      simpa [X86.observeBiosEvents,step] using ih (world := nextWorld) (middle := middle) tail right

macro "assembly_world_branches" laws:ident : tactic => `(tactic| (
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
    intro st st1 st2 address function arguments environment values result firstEvents secondEvents heap next root expressionCell notQuote notCond sequenced applied collected sequencedIH appliedIH
    exact observed_bios_events_append sequencedIH appliedIH
  next =>
    intro st environment
    rfl
  next =>
    intro st st1 st2 arguments expression savedTail environment value values firstEvents secondEvents nonNil fields evaluated remaining evaluatedIH remainingIH
    exact observed_bios_events_append evaluatedIH remainingIH
  next =>
    intro st st1 st2 clauses clause rest test payload environment predicate currentClause currentRest ignored bodyTail body bodyRest result firstEvents secondEvents clausesCell testCell tested positive currentCell currentFields bodyFields chosen testedIH chosenIH
    exact observed_bios_events_append testedIH chosenIH
  next =>
    intro st st1 st2 clauses clause rest test payload environment ignored tail result firstEvents secondEvents clausesCell testCell tested currentCell remaining testedIH remainingIH
    exact observed_bios_events_append testedIH remainingIH
  next =>
    intro st data out address arguments environment tag functionTail parameters savedBodyTail ignored bodyTail body rest extended result events functionCell parameterCell paired currentTail currentBody evaluated evaluatedIH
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
    exact PrimitiveWorldLaw.read $laws primitive
  next =>
    intro st out symbol arguments environment p rest result events kind fields primitive
    exact PrimitiveWorldLaw.print $laws primitive
))

/-- Conditional structural event/world invariant. Concrete primitive laws and
actual CPU/world execution remain separate end-to-end proof obligations. -/
theorem eval_world_observed {effects : PrimitiveEffects} (laws : PrimitiveWorldLaw effects)
    {st out : EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    (run : Eval effects st expression environment out result events) :
    X86.observeBiosEvents st.world events = some out.world := by
  refine Eval.rec
    (motive_1 := fun st expression environment out result events _ =>
      X86.observeBiosEvents st.world events = some out.world)
    (motive_2 := fun st arguments environment out result events _ =>
      X86.observeBiosEvents st.world events = some out.world)
    (motive_3 := fun st clauses environment out result events _ =>
      X86.observeBiosEvents st.world events = some out.world)
    (motive_4 := fun st function arguments environment out result events _ =>
      X86.observeBiosEvents st.world events = some out.world)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  assembly_world_branches laws

/-- Conditional structural event/world invariant. Concrete primitive laws and
actual CPU/world execution remain separate end-to-end proof obligations. -/
theorem evlis_world_observed {effects : PrimitiveEffects} (laws : PrimitiveWorldLaw effects)
    {st out : EvalState} {arguments environment result : Ptr} {events : List X86.BiosEvent}
    (run : Evlis effects st arguments environment out result events) :
    X86.observeBiosEvents st.world events = some out.world := by
  refine Evlis.rec
    (motive_1 := fun st expression environment out result events _ =>
      X86.observeBiosEvents st.world events = some out.world)
    (motive_2 := fun st arguments environment out result events _ =>
      X86.observeBiosEvents st.world events = some out.world)
    (motive_3 := fun st clauses environment out result events _ =>
      X86.observeBiosEvents st.world events = some out.world)
    (motive_4 := fun st function arguments environment out result events _ =>
      X86.observeBiosEvents st.world events = some out.world)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  assembly_world_branches laws

/-- Conditional structural event/world invariant. Concrete primitive laws and
actual CPU/world execution remain separate end-to-end proof obligations. -/
theorem evcon_world_observed {effects : PrimitiveEffects} (laws : PrimitiveWorldLaw effects)
    {st out : EvalState} {clauses environment result : Ptr} {events : List X86.BiosEvent}
    (run : Evcon effects st clauses environment out result events) :
    X86.observeBiosEvents st.world events = some out.world := by
  refine Evcon.rec
    (motive_1 := fun st expression environment out result events _ =>
      X86.observeBiosEvents st.world events = some out.world)
    (motive_2 := fun st arguments environment out result events _ =>
      X86.observeBiosEvents st.world events = some out.world)
    (motive_3 := fun st clauses environment out result events _ =>
      X86.observeBiosEvents st.world events = some out.world)
    (motive_4 := fun st function arguments environment out result events _ =>
      X86.observeBiosEvents st.world events = some out.world)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  assembly_world_branches laws

/-- Conditional structural event/world invariant. Concrete primitive laws and
actual CPU/world execution remain separate end-to-end proof obligations. -/
theorem apply_world_observed {effects : PrimitiveEffects} (laws : PrimitiveWorldLaw effects)
    {st out : EvalState} {function arguments environment result : Ptr} {events : List X86.BiosEvent}
    (run : Apply effects st function arguments environment out result events) :
    X86.observeBiosEvents st.world events = some out.world := by
  refine Apply.rec
    (motive_1 := fun st expression environment out result events _ =>
      X86.observeBiosEvents st.world events = some out.world)
    (motive_2 := fun st arguments environment out result events _ =>
      X86.observeBiosEvents st.world events = some out.world)
    (motive_3 := fun st clauses environment out result events _ =>
      X86.observeBiosEvents st.world events = some out.world)
    (motive_4 := fun st function arguments environment out result events _ =>
      X86.observeBiosEvents st.world events = some out.world)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  assembly_world_branches laws

end SectorLisp.AssemblyLisp

#print axioms SectorLisp.AssemblyLisp.observed_bios_events_append
#print axioms SectorLisp.AssemblyLisp.eval_world_observed
#print axioms SectorLisp.AssemblyLisp.evlis_world_observed
#print axioms SectorLisp.AssemblyLisp.evcon_world_observed
#print axioms SectorLisp.AssemblyLisp.apply_world_observed
