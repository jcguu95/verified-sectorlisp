import SectorLisp.X86.RuntimeCondFirstReturnRefinement
import SectorLisp.X86.RuntimeEvlisNilFirstReturnRefinement
import SectorLisp.X86.RuntimeCarFirstReturnRefinement

namespace SectorLisp.X86

/-- A larger initial allowance contains the smaller contract at the same
actual machine state. Only arithmetic room is weakened; the full runtime,
spare RAM, environment and loaded code are retained. -/
theorem runtime_call_pre_reserve_weaken {semantic : AssemblyConcrete.RuntimeEvalState} {machine : State}
    {limit larger smaller : Nat} {environment : Ptr}
    (parent : RuntimeCallPre semantic machine limit larger environment)
    (covered : smaller≤larger) : RuntimeCallPre semantic machine limit smaller environment :=
  ⟨parent.representation,parent.code,parent.cs,parent.ss,parent.es,parent.bx,parent.direction,
    runtime_stack_room_weaken parent.room covered,parent.environmentWord,parent.environmentBound⟩

/-- The Eval entry retains its actual IP, pointer words and bounds while
using the smaller arithmetic allowance at the identical initial state. -/
theorem runtime_eval_entry_reserve_weaken {semantic : AssemblyConcrete.RuntimeEvalState} {machine : State}
    {limit larger smaller : Nat} {expression environment : Ptr}
    (parent : RuntimeEvalEntry semantic machine limit larger expression environment)
    (covered : smaller≤larger) : RuntimeEvalEntry semantic machine limit smaller expression environment :=
  ⟨runtime_call_pre_reserve_weaken parent.toRuntimeCallPre covered,parent.entry,parent.expressionWord,parent.expressionBound⟩

/-- The uniform Eval first return theorem at a smaller reserve
applies to every entry with a larger reserve. The observation, initial
invariant, output representation and exact world/events stay identical. -/
theorem runtime_eval_first_return_goal_reserve_mono {input output : AssemblyConcrete.RuntimeEvalState}
    {limit smaller larger : Nat} {expression environment result : Ptr} {events : List BiosEvent}
    (covered : smaller≤larger)
    (goal : RuntimeEvalFirstReturnGoal input output limit smaller expression environment result events) :
    RuntimeEvalFirstReturnGoal input output limit larger expression environment result events := by
  intro before parent invariant
  exact goal before (runtime_eval_entry_reserve_weaken parent covered) invariant

/-- The uniform Eval observed theorem at a smaller reserve
applies to every entry with a larger reserve. The observation, initial
invariant, output representation and exact world/events stay identical. -/
theorem runtime_eval_observed_goal_reserve_mono {input output : AssemblyConcrete.RuntimeEvalState}
    {limit smaller larger : Nat} {expression environment result : Ptr} {events : List BiosEvent}
    (covered : smaller≤larger)
    (goal : RuntimeEvalObservedGoal input output limit smaller expression environment result events) :
    RuntimeEvalObservedGoal input output limit larger expression environment result events := by
  intro before parent invariant
  exact goal before (runtime_eval_entry_reserve_weaken parent covered) invariant

/-- Both constructive existence and universal correctness lift through the
same actual initial entry. This arithmetic transport supplies no recursive
IH or successful machine witness and does not complete the mutual proof. -/
theorem runtime_eval_first_return_pair_reserve_mono {input output : AssemblyConcrete.RuntimeEvalState}
    {limit smaller larger : Nat} {expression environment result : Ptr} {events : List BiosEvent}
    (covered : smaller≤larger)
    (pair : RuntimeEvalFirstReturnGoal input output limit smaller expression environment result events ∧
      RuntimeEvalObservedGoal input output limit smaller expression environment result events) :
    RuntimeEvalFirstReturnGoal input output limit larger expression environment result events ∧
      RuntimeEvalObservedGoal input output limit larger expression environment result events :=
  ⟨runtime_eval_first_return_goal_reserve_mono covered pair.1,
    runtime_eval_observed_goal_reserve_mono covered pair.2⟩

/-- The Evlis entry retains its actual IP, pointer words and bounds while
using the smaller arithmetic allowance at the identical initial state. -/
theorem runtime_evlis_entry_reserve_weaken {semantic : AssemblyConcrete.RuntimeEvalState} {machine : State}
    {limit larger smaller : Nat} {arguments environment : Ptr}
    (parent : RuntimeEvlisEntry semantic machine limit larger arguments environment)
    (covered : smaller≤larger) : RuntimeEvlisEntry semantic machine limit smaller arguments environment :=
  ⟨runtime_call_pre_reserve_weaken parent.toRuntimeCallPre covered,parent.entry,parent.argumentsWord,parent.argumentsBound⟩

/-- The uniform Evlis first return theorem at a smaller reserve
applies to every entry with a larger reserve. The observation, initial
invariant, output representation and exact world/events stay identical. -/
theorem runtime_evlis_first_return_goal_reserve_mono {input output : AssemblyConcrete.RuntimeEvalState}
    {limit smaller larger : Nat} {arguments environment result : Ptr} {events : List BiosEvent}
    (covered : smaller≤larger)
    (goal : RuntimeEvlisFirstReturnGoal input output limit smaller arguments environment result events) :
    RuntimeEvlisFirstReturnGoal input output limit larger arguments environment result events := by
  intro before parent invariant
  exact goal before (runtime_evlis_entry_reserve_weaken parent covered) invariant

/-- The uniform Evlis observed theorem at a smaller reserve
applies to every entry with a larger reserve. The observation, initial
invariant, output representation and exact world/events stay identical. -/
theorem runtime_evlis_observed_goal_reserve_mono {input output : AssemblyConcrete.RuntimeEvalState}
    {limit smaller larger : Nat} {arguments environment result : Ptr} {events : List BiosEvent}
    (covered : smaller≤larger)
    (goal : RuntimeEvlisObservedGoal input output limit smaller arguments environment result events) :
    RuntimeEvlisObservedGoal input output limit larger arguments environment result events := by
  intro before parent invariant
  exact goal before (runtime_evlis_entry_reserve_weaken parent covered) invariant

/-- Both constructive existence and universal correctness lift through the
same actual initial entry. This arithmetic transport supplies no recursive
IH or successful machine witness and does not complete the mutual proof. -/
theorem runtime_evlis_first_return_pair_reserve_mono {input output : AssemblyConcrete.RuntimeEvalState}
    {limit smaller larger : Nat} {arguments environment result : Ptr} {events : List BiosEvent}
    (covered : smaller≤larger)
    (pair : RuntimeEvlisFirstReturnGoal input output limit smaller arguments environment result events ∧
      RuntimeEvlisObservedGoal input output limit smaller arguments environment result events) :
    RuntimeEvlisFirstReturnGoal input output limit larger arguments environment result events ∧
      RuntimeEvlisObservedGoal input output limit larger arguments environment result events :=
  ⟨runtime_evlis_first_return_goal_reserve_mono covered pair.1,
    runtime_evlis_observed_goal_reserve_mono covered pair.2⟩

/-- The Evcon entry retains its actual IP, pointer words and bounds while
using the smaller arithmetic allowance at the identical initial state. -/
theorem runtime_evcon_entry_reserve_weaken {semantic : AssemblyConcrete.RuntimeEvalState} {machine : State}
    {limit larger smaller : Nat} {clauses environment : Ptr}
    (parent : RuntimeEvconEntry semantic machine limit larger clauses environment)
    (covered : smaller≤larger) : RuntimeEvconEntry semantic machine limit smaller clauses environment :=
  ⟨runtime_call_pre_reserve_weaken parent.toRuntimeCallPre covered,parent.entry,parent.clausesWord,parent.clausesBound⟩

/-- The uniform Evcon first return theorem at a smaller reserve
applies to every entry with a larger reserve. The observation, initial
invariant, output representation and exact world/events stay identical. -/
theorem runtime_evcon_first_return_goal_reserve_mono {input output : AssemblyConcrete.RuntimeEvalState}
    {limit smaller larger : Nat} {clauses environment result : Ptr} {events : List BiosEvent}
    (covered : smaller≤larger)
    (goal : RuntimeEvconFirstReturnGoal input output limit smaller clauses environment result events) :
    RuntimeEvconFirstReturnGoal input output limit larger clauses environment result events := by
  intro before parent invariant
  exact goal before (runtime_evcon_entry_reserve_weaken parent covered) invariant

/-- The uniform Evcon observed theorem at a smaller reserve
applies to every entry with a larger reserve. The observation, initial
invariant, output representation and exact world/events stay identical. -/
theorem runtime_evcon_observed_goal_reserve_mono {input output : AssemblyConcrete.RuntimeEvalState}
    {limit smaller larger : Nat} {clauses environment result : Ptr} {events : List BiosEvent}
    (covered : smaller≤larger)
    (goal : RuntimeEvconObservedGoal input output limit smaller clauses environment result events) :
    RuntimeEvconObservedGoal input output limit larger clauses environment result events := by
  intro before parent invariant
  exact goal before (runtime_evcon_entry_reserve_weaken parent covered) invariant

/-- Both constructive existence and universal correctness lift through the
same actual initial entry. This arithmetic transport supplies no recursive
IH or successful machine witness and does not complete the mutual proof. -/
theorem runtime_evcon_first_return_pair_reserve_mono {input output : AssemblyConcrete.RuntimeEvalState}
    {limit smaller larger : Nat} {clauses environment result : Ptr} {events : List BiosEvent}
    (covered : smaller≤larger)
    (pair : RuntimeEvconFirstReturnGoal input output limit smaller clauses environment result events ∧
      RuntimeEvconObservedGoal input output limit smaller clauses environment result events) :
    RuntimeEvconFirstReturnGoal input output limit larger clauses environment result events ∧
      RuntimeEvconObservedGoal input output limit larger clauses environment result events :=
  ⟨runtime_evcon_first_return_goal_reserve_mono covered pair.1,
    runtime_evcon_observed_goal_reserve_mono covered pair.2⟩

/-- The Apply entry retains its actual IP, pointer words and bounds while
using the smaller arithmetic allowance at the identical initial state. -/
theorem runtime_apply_entry_reserve_weaken {semantic : AssemblyConcrete.RuntimeEvalState} {machine : State}
    {limit larger smaller : Nat} {function arguments environment : Ptr}
    (parent : RuntimeApplyEntry semantic machine limit larger function arguments environment)
    (covered : smaller≤larger) : RuntimeApplyEntry semantic machine limit smaller function arguments environment :=
  ⟨runtime_call_pre_reserve_weaken parent.toRuntimeCallPre covered,parent.entry,parent.functionWord,parent.functionBound,parent.argumentsWord,parent.argumentsBound⟩

/-- The uniform Apply first return theorem at a smaller reserve
applies to every entry with a larger reserve. The observation, initial
invariant, output representation and exact world/events stay identical. -/
theorem runtime_apply_first_return_goal_reserve_mono {input output : AssemblyConcrete.RuntimeEvalState}
    {limit smaller larger : Nat} {function arguments environment result : Ptr} {events : List BiosEvent}
    (covered : smaller≤larger)
    (goal : RuntimeApplyFirstReturnGoal input output limit smaller function arguments environment result events) :
    RuntimeApplyFirstReturnGoal input output limit larger function arguments environment result events := by
  intro before parent invariant
  exact goal before (runtime_apply_entry_reserve_weaken parent covered) invariant

/-- The uniform Apply observed theorem at a smaller reserve
applies to every entry with a larger reserve. The observation, initial
invariant, output representation and exact world/events stay identical. -/
theorem runtime_apply_observed_goal_reserve_mono {input output : AssemblyConcrete.RuntimeEvalState}
    {limit smaller larger : Nat} {function arguments environment result : Ptr} {events : List BiosEvent}
    (covered : smaller≤larger)
    (goal : RuntimeApplyObservedGoal input output limit smaller function arguments environment result events) :
    RuntimeApplyObservedGoal input output limit larger function arguments environment result events := by
  intro before parent invariant
  exact goal before (runtime_apply_entry_reserve_weaken parent covered) invariant

/-- Both constructive existence and universal correctness lift through the
same actual initial entry. This arithmetic transport supplies no recursive
IH or successful machine witness and does not complete the mutual proof. -/
theorem runtime_apply_first_return_pair_reserve_mono {input output : AssemblyConcrete.RuntimeEvalState}
    {limit smaller larger : Nat} {function arguments environment result : Ptr} {events : List BiosEvent}
    (covered : smaller≤larger)
    (pair : RuntimeApplyFirstReturnGoal input output limit smaller function arguments environment result events ∧
      RuntimeApplyObservedGoal input output limit smaller function arguments environment result events) :
    RuntimeApplyFirstReturnGoal input output limit larger function arguments environment result events ∧
      RuntimeApplyObservedGoal input output limit larger function arguments environment result events :=
  ⟨runtime_apply_first_return_goal_reserve_mono covered pair.1,
    runtime_apply_observed_goal_reserve_mono covered pair.2⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.runtime_call_pre_reserve_weaken
#print axioms SectorLisp.X86.runtime_eval_entry_reserve_weaken
#print axioms SectorLisp.X86.runtime_eval_first_return_goal_reserve_mono
#print axioms SectorLisp.X86.runtime_eval_observed_goal_reserve_mono
#print axioms SectorLisp.X86.runtime_eval_first_return_pair_reserve_mono
#print axioms SectorLisp.X86.runtime_evlis_entry_reserve_weaken
#print axioms SectorLisp.X86.runtime_evlis_first_return_goal_reserve_mono
#print axioms SectorLisp.X86.runtime_evlis_observed_goal_reserve_mono
#print axioms SectorLisp.X86.runtime_evlis_first_return_pair_reserve_mono
#print axioms SectorLisp.X86.runtime_evcon_entry_reserve_weaken
#print axioms SectorLisp.X86.runtime_evcon_first_return_goal_reserve_mono
#print axioms SectorLisp.X86.runtime_evcon_observed_goal_reserve_mono
#print axioms SectorLisp.X86.runtime_evcon_first_return_pair_reserve_mono
#print axioms SectorLisp.X86.runtime_apply_entry_reserve_weaken
#print axioms SectorLisp.X86.runtime_apply_first_return_goal_reserve_mono
#print axioms SectorLisp.X86.runtime_apply_observed_goal_reserve_mono
#print axioms SectorLisp.X86.runtime_apply_first_return_pair_reserve_mono
