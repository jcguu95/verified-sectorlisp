import SectorLisp.AssemblyConcreteEval
import SectorLisp.X86.ReaderPrintNames

namespace SectorLisp.AssemblyConcrete

open X86

set_option maxRecDepth 16384
set_option maxHeartbeats 40000000

/-- The complete evaluator retains ordered initial records and only appends
names. The semantic frontier is monotone; this alone asserts no RAM frame or
machine execution. Actual representations remain separate proof obligations. -/
def RuntimeNameFrame (st out : RuntimeEvalState) : Prop :=
  st.finish≤out.finish ∧ ∃ added : List (Nat × List Byte), out.records=st.records++added

theorem runtime_name_frame_same {st out : RuntimeEvalState}
    (records : out.records=st.records) (finish : out.finish=st.finish) : RuntimeNameFrame st out := by
  refine ⟨?_,⟨[],?_⟩⟩
  · simpa only [finish] using Nat.le_refl st.finish
  · simpa only [List.append_nil] using records

theorem runtime_name_frame_trans {st middle out : RuntimeEvalState}
    (first : RuntimeNameFrame st middle) (second : RuntimeNameFrame middle out) : RuntimeNameFrame st out := by
  obtain ⟨firstAdded,firstRecords⟩ := first.2
  obtain ⟨secondAdded,secondRecords⟩ := second.2
  refine ⟨Nat.le_trans first.1 second.1,⟨firstAdded++secondAdded,?_⟩⟩
  rw [secondRecords,firstRecords,List.append_assoc]

macro "concrete_name_frame_branches" : tactic => `(tactic| (
  next =>
    intro st environment
    exact runtime_name_frame_same rfl rfl
  next =>
    intro st symbol environment result nonNil lookup
    exact runtime_name_frame_same rfl rfl
  next =>
    intro st address arguments environment value rest expressionCell argumentCell
    exact runtime_name_frame_same rfl rfl
  next =>
    intro st out address clauses environment result events expressionCell conditional conditionalIH
    exact conditionalIH
  next =>
    intro st st1 st2 address function arguments environment values result firstEvents secondEvents heap next root
      expressionCell notQuote notCond sequenced applied collected sequencedIH appliedIH
    exact runtime_name_frame_trans sequencedIH appliedIH
  next =>
    intro st environment
    exact runtime_name_frame_same rfl rfl
  next =>
    intro st st1 st2 arguments expression savedTail environment value values firstEvents secondEvents
      nonNil fields evaluated remaining evaluatedIH remainingIH
    exact runtime_name_frame_trans evaluatedIH remainingIH
  next =>
    intro st st1 st2 clauses clause rest test payload environment predicate currentClause currentRest ignored
      bodyTail body bodyRest result firstEvents secondEvents clausesCell testCell tested positive
      currentCell currentFields bodyFields chosen testedIH chosenIH
    exact runtime_name_frame_trans testedIH chosenIH
  next =>
    intro st st1 st2 clauses clause rest test payload environment ignored tail result firstEvents secondEvents
      clausesCell testCell tested currentCell remaining testedIH remainingIH
    exact runtime_name_frame_trans testedIH remainingIH
  next =>
    intro st data out address arguments environment tag functionTail parameters savedBodyTail ignored bodyTail body rest
      extended result events functionCell parameterCell paired currentTail currentBody evaluated evaluatedIH
    exact evaluatedIH
  next =>
    intro st out symbol arguments environment function result events kind lookup applied appliedIH
    exact appliedIH
  next =>
    intro st symbol arguments environment p tail q rest kind fields tailFields
    exact runtime_name_frame_same rfl rfl
  next =>
    intro st symbol arguments environment p tail q rest kind fields tailFields
    exact runtime_name_frame_same rfl rfl
  next =>
    intro st symbol arguments environment p rest kind fields
    exact runtime_name_frame_same rfl rfl
  next =>
    intro st symbol arguments environment p rest x y kind fields objectFields
    exact runtime_name_frame_same rfl rfl
  next =>
    intro st symbol arguments environment p rest x y kind fields objectFields
    exact runtime_name_frame_same rfl rfl
  next =>
    intro st out symbol arguments environment p rest result events kind fields primitive
    exact read_effect_metadata primitive
  next =>
    intro st out symbol arguments environment p rest result events kind fields primitive
    exact runtime_name_frame_same (print_effect_metadata primitive).1 (print_effect_metadata primitive).2
))

theorem eval_name_frame {readerContext : AssemblyReader.ReaderContext}
    {printContext : AssemblyPrinter.PrintContext} {st out : RuntimeEvalState}
    {expression environment result : Ptr} {events : List BiosEvent}
    (run : Eval readerContext printContext st expression environment out result events) : RuntimeNameFrame st out := by
  refine Eval.rec
    (motive_1 := fun st expression environment out result events _ => RuntimeNameFrame st out)
    (motive_2 := fun st arguments environment out result events _ => RuntimeNameFrame st out)
    (motive_3 := fun st clauses environment out result events _ => RuntimeNameFrame st out)
    (motive_4 := fun st function arguments environment out result events _ => RuntimeNameFrame st out)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  concrete_name_frame_branches

theorem evlis_name_frame {readerContext : AssemblyReader.ReaderContext}
    {printContext : AssemblyPrinter.PrintContext} {st out : RuntimeEvalState}
    {arguments environment result : Ptr} {events : List BiosEvent}
    (run : Evlis readerContext printContext st arguments environment out result events) : RuntimeNameFrame st out := by
  refine Evlis.rec
    (motive_1 := fun st expression environment out result events _ => RuntimeNameFrame st out)
    (motive_2 := fun st arguments environment out result events _ => RuntimeNameFrame st out)
    (motive_3 := fun st clauses environment out result events _ => RuntimeNameFrame st out)
    (motive_4 := fun st function arguments environment out result events _ => RuntimeNameFrame st out)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  concrete_name_frame_branches

theorem evcon_name_frame {readerContext : AssemblyReader.ReaderContext}
    {printContext : AssemblyPrinter.PrintContext} {st out : RuntimeEvalState}
    {clauses environment result : Ptr} {events : List BiosEvent}
    (run : Evcon readerContext printContext st clauses environment out result events) : RuntimeNameFrame st out := by
  refine Evcon.rec
    (motive_1 := fun st expression environment out result events _ => RuntimeNameFrame st out)
    (motive_2 := fun st arguments environment out result events _ => RuntimeNameFrame st out)
    (motive_3 := fun st clauses environment out result events _ => RuntimeNameFrame st out)
    (motive_4 := fun st function arguments environment out result events _ => RuntimeNameFrame st out)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  concrete_name_frame_branches

theorem apply_name_frame {readerContext : AssemblyReader.ReaderContext}
    {printContext : AssemblyPrinter.PrintContext} {st out : RuntimeEvalState}
    {function arguments environment result : Ptr} {events : List BiosEvent}
    (run : Apply readerContext printContext st function arguments environment out result events) : RuntimeNameFrame st out := by
  refine Apply.rec
    (motive_1 := fun st expression environment out result events _ => RuntimeNameFrame st out)
    (motive_2 := fun st arguments environment out result events _ => RuntimeNameFrame st out)
    (motive_3 := fun st clauses environment out result events _ => RuntimeNameFrame st out)
    (motive_4 := fun st function arguments environment out result events _ => RuntimeNameFrame st out)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  concrete_name_frame_branches

/-- Existing first offset lookups retain exactly their previous bytes after
any finite concrete evaluator run. New names use the carried updated map. -/
theorem runtime_name_frame_lookup {st out : RuntimeEvalState} (frame : RuntimeNameFrame st out)
    {offset : Nat} {name : List Byte} (found : runtimeNames st offset=some name) :
    runtimeNames out offset=some name := by
  obtain ⟨added,records⟩ := frame.2
  change lookupInitialOffset offset out.records=some name
  rw [records]
  exact lookup_initial_offset_append_preserves found added

/-- A complete run's final frontier budget derives the initial table floor,
including its terminating empty record, without an intermediate-state oracle. -/
theorem runtime_name_frame_initial_floor {st out : RuntimeEvalState} {floor : Nat}
    (frame : RuntimeNameFrame st out) (bound : out.finish+1≤floor) : st.finish+1≤floor := by
  have monotone := frame.1
  omega

end SectorLisp.AssemblyConcrete

#print axioms SectorLisp.AssemblyConcrete.runtime_name_frame_same
#print axioms SectorLisp.AssemblyConcrete.runtime_name_frame_trans
#print axioms SectorLisp.AssemblyConcrete.eval_name_frame
#print axioms SectorLisp.AssemblyConcrete.evlis_name_frame
#print axioms SectorLisp.AssemblyConcrete.evcon_name_frame
#print axioms SectorLisp.AssemblyConcrete.apply_name_frame
#print axioms SectorLisp.AssemblyConcrete.runtime_name_frame_lookup
#print axioms SectorLisp.AssemblyConcrete.runtime_name_frame_initial_floor
