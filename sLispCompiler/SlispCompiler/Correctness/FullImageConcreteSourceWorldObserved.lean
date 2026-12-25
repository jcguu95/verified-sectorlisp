/- Exact source BIOS worlds for all18 original concrete rules, including
   finite READ and full PRINT requests. No machine run or assumed successful
   history is needed. Aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImagePaddedReadSourceResources
import SectorLisp.AssemblyReadWorld
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 SectorLisp.AssemblyConcrete
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

theorem fullImage_concrete_read_effect_world_observed
    {context : AssemblyReader.ReaderContext} {input output : RuntimeEvalState}
    {arguments first environment result : Ptr} {events : List BiosEvent}
    (effect : ReadEffect context input arguments first environment output result events) :
    observeBiosEvents input.eval.world events=some output.eval.world := by
  cases effect with
  | realized fetched reader => exact AssemblyReader.read_world_observed reader

theorem fullImage_concrete_print_effect_world_observed
    {context : AssemblyPrinter.PrintContext} {input output : RuntimeEvalState}
    {arguments first environment result : Ptr} {events : List BiosEvent}
    (effect : PrintEffect context input arguments first environment output result events) :
    observeBiosEvents input.eval.world events=some output.eval.world := by
  cases effect with
  | realized printer =>
    obtain ⟨registers,requests,printed,word,bound,outputEq,eventEq⟩ := printer
    simpa [outputEq,eventEq,AssemblyPrinter.printedState] using
      AssemblyReader.teletype_requests_observed input.eval.world requests

macro "full_image_concrete_world_branches" : tactic => `(tactic| (
  next => intro st environment; rfl
  next => intro st symbol environment result nonNil lookup; rfl
  next => intro st address arguments environment value rest expressionCell argumentCell; rfl
  next => intro st out address clauses environment result events expressionCell conditional conditionalIH; exact conditionalIH
  next =>
    intro st st1 st2 address function arguments environment values result firstEvents secondEvents heap next root
      expressionCell notQuote notCond sequenced applied collected sequencedIH appliedIH
    exact AssemblyLisp.observed_bios_events_append sequencedIH appliedIH
  next => intro st environment; rfl
  next =>
    intro st st1 st2 arguments expression savedTail environment value values firstEvents secondEvents
      nonNil fields evaluated remaining evaluatedIH remainingIH
    exact AssemblyLisp.observed_bios_events_append evaluatedIH remainingIH
  next =>
    intro st st1 st2 clauses clause rest test payload environment predicate currentClause currentRest ignored
      bodyTail body bodyRest result firstEvents secondEvents clausesCell testCell tested positive
      currentCell currentFields bodyFields chosen testedIH chosenIH
    exact AssemblyLisp.observed_bios_events_append testedIH chosenIH
  next =>
    intro st st1 st2 clauses clause rest test payload environment ignored tail result firstEvents secondEvents
      clausesCell testCell tested currentCell remaining testedIH remainingIH
    exact AssemblyLisp.observed_bios_events_append testedIH remainingIH
  next =>
    intro st data out address arguments environment tag functionTail parameters savedBodyTail ignored bodyTail body rest
      extended result events functionCell parameterCell paired currentTail currentBody evaluated evaluatedIH
    exact evaluatedIH
  next => intro st out symbol arguments environment function result events kind lookup applied appliedIH; exact appliedIH
  next => intro st symbol arguments environment p tail q rest kind fields tailFields; rfl
  next => intro st symbol arguments environment p tail q rest kind fields tailFields; rfl
  next => intro st symbol arguments environment p rest kind fields; rfl
  next => intro st symbol arguments environment p rest x y kind fields objectFields; rfl
  next => intro st symbol arguments environment p rest x y kind fields objectFields; rfl
  next => intro st out symbol arguments environment p rest result events kind fields effect; exact fullImage_concrete_read_effect_world_observed effect
  next => intro st out symbol arguments environment p rest result events kind fields effect; exact fullImage_concrete_print_effect_world_observed effect
))

theorem fullImage_concrete_eval_source_world_observed {reader : AssemblyReader.ReaderContext} {printer : AssemblyPrinter.PrintContext}
    {input output : RuntimeEvalState} {expression environment result : Ptr} {events : List BiosEvent}
    (source : AssemblyConcrete.Eval reader printer input expression environment output result events) :
    observeBiosEvents input.eval.world events=some output.eval.world := by
  refine AssemblyConcrete.Eval.rec
    (motive_1 := fun st expression environment out result events _ => observeBiosEvents st.eval.world events=some out.eval.world)
    (motive_2 := fun st arguments environment out result events _ => observeBiosEvents st.eval.world events=some out.eval.world)
    (motive_3 := fun st clauses environment out result events _ => observeBiosEvents st.eval.world events=some out.eval.world)
    (motive_4 := fun st function arguments environment out result events _ => observeBiosEvents st.eval.world events=some out.eval.world)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  full_image_concrete_world_branches

theorem fullImage_concrete_evlis_source_world_observed {reader : AssemblyReader.ReaderContext} {printer : AssemblyPrinter.PrintContext}
    {input output : RuntimeEvalState} {arguments environment result : Ptr} {events : List BiosEvent}
    (source : AssemblyConcrete.Evlis reader printer input arguments environment output result events) :
    observeBiosEvents input.eval.world events=some output.eval.world := by
  refine AssemblyConcrete.Evlis.rec
    (motive_1 := fun st expression environment out result events _ => observeBiosEvents st.eval.world events=some out.eval.world)
    (motive_2 := fun st arguments environment out result events _ => observeBiosEvents st.eval.world events=some out.eval.world)
    (motive_3 := fun st clauses environment out result events _ => observeBiosEvents st.eval.world events=some out.eval.world)
    (motive_4 := fun st function arguments environment out result events _ => observeBiosEvents st.eval.world events=some out.eval.world)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  full_image_concrete_world_branches

theorem fullImage_concrete_evcon_source_world_observed {reader : AssemblyReader.ReaderContext} {printer : AssemblyPrinter.PrintContext}
    {input output : RuntimeEvalState} {clauses environment result : Ptr} {events : List BiosEvent}
    (source : AssemblyConcrete.Evcon reader printer input clauses environment output result events) :
    observeBiosEvents input.eval.world events=some output.eval.world := by
  refine AssemblyConcrete.Evcon.rec
    (motive_1 := fun st expression environment out result events _ => observeBiosEvents st.eval.world events=some out.eval.world)
    (motive_2 := fun st arguments environment out result events _ => observeBiosEvents st.eval.world events=some out.eval.world)
    (motive_3 := fun st clauses environment out result events _ => observeBiosEvents st.eval.world events=some out.eval.world)
    (motive_4 := fun st function arguments environment out result events _ => observeBiosEvents st.eval.world events=some out.eval.world)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  full_image_concrete_world_branches

theorem fullImage_concrete_apply_source_world_observed {reader : AssemblyReader.ReaderContext} {printer : AssemblyPrinter.PrintContext}
    {input output : RuntimeEvalState} {function arguments environment result : Ptr} {events : List BiosEvent}
    (source : AssemblyConcrete.Apply reader printer input function arguments environment output result events) :
    observeBiosEvents input.eval.world events=some output.eval.world := by
  refine AssemblyConcrete.Apply.rec
    (motive_1 := fun st expression environment out result events _ => observeBiosEvents st.eval.world events=some out.eval.world)
    (motive_2 := fun st arguments environment out result events _ => observeBiosEvents st.eval.world events=some out.eval.world)
    (motive_3 := fun st clauses environment out result events _ => observeBiosEvents st.eval.world events=some out.eval.world)
    (motive_4 := fun st function arguments environment out result events _ => observeBiosEvents st.eval.world events=some out.eval.world)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  full_image_concrete_world_branches

theorem fullImage_padded_eval_source_world_observed {policy : StackPolicy} {limit reserve : Nat}
    {input output : RuntimeEvalState} {expression environment result : Ptr} {events : List BiosEvent}
    (source : RuntimeEvalPaddedResourceBudget policy limit input expression environment output result events reserve) :
    observeBiosEvents input.eval.world events=some output.eval.world :=
  fullImage_concrete_eval_source_world_observed (runtime_eval_padded_resource_budget_semantics source)

theorem fullImage_padded_evlis_source_world_observed {policy : StackPolicy} {limit reserve : Nat}
    {input output : RuntimeEvalState} {arguments environment result : Ptr} {events : List BiosEvent}
    (source : RuntimeEvlisPaddedResourceBudget policy limit input arguments environment output result events reserve) :
    observeBiosEvents input.eval.world events=some output.eval.world :=
  fullImage_concrete_evlis_source_world_observed (runtime_evlis_padded_resource_budget_semantics source)

theorem fullImage_padded_evcon_source_world_observed {policy : StackPolicy} {limit reserve : Nat}
    {input output : RuntimeEvalState} {clauses environment result : Ptr} {events : List BiosEvent}
    (source : RuntimeEvconPaddedResourceBudget policy limit input clauses environment output result events reserve) :
    observeBiosEvents input.eval.world events=some output.eval.world :=
  fullImage_concrete_evcon_source_world_observed (runtime_evcon_padded_resource_budget_semantics source)

theorem fullImage_padded_apply_source_world_observed {policy : StackPolicy} {limit reserve : Nat}
    {input output : RuntimeEvalState} {function arguments environment result : Ptr} {events : List BiosEvent}
    (source : RuntimeApplyPaddedResourceBudget policy limit input function arguments environment output result events reserve) :
    observeBiosEvents input.eval.world events=some output.eval.world :=
  fullImage_concrete_apply_source_world_observed (runtime_apply_padded_resource_budget_semantics source)
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_concrete_read_effect_world_observed
#print axioms SlispCompiler.Correctness.fullImage_concrete_print_effect_world_observed
#print axioms SlispCompiler.Correctness.fullImage_concrete_eval_source_world_observed
#print axioms SlispCompiler.Correctness.fullImage_concrete_evlis_source_world_observed
#print axioms SlispCompiler.Correctness.fullImage_concrete_evcon_source_world_observed
#print axioms SlispCompiler.Correctness.fullImage_concrete_apply_source_world_observed
#print axioms SlispCompiler.Correctness.fullImage_padded_eval_source_world_observed
#print axioms SlispCompiler.Correctness.fullImage_padded_evlis_source_world_observed
#print axioms SlispCompiler.Correctness.fullImage_padded_evcon_source_world_observed
#print axioms SlispCompiler.Correctness.fullImage_padded_apply_source_world_observed
