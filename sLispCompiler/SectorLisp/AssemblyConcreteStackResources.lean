import SectorLisp.AssemblyConcreteStackProjection
import SectorLisp.AssemblyConcreteNames
import SectorLisp.X86.GcStack

namespace SectorLisp.AssemblyConcrete

open X86

set_option maxRecDepth 16384
set_option maxHeartbeats 40000000

theorem application_stack_reserve_bounds (policy : StackPolicy) (st : RuntimeEvalState)
    (result : Ptr) (evlisReserve applyReserve : Nat) :
    let reserve := applicationStackReserve policy st result evlisReserve applyReserve
    16≤reserve ∧ 8+evlisReserve≤reserve ∧ 6+applyReserve≤reserve ∧
      4+policy.gcReserve st result≤reserve := by
  unfold applicationStackReserve
  exact ⟨Nat.le_max_left _ _,
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _),
    Nat.le_trans (Nat.le_max_left _ _)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)),
    Nat.le_trans (Nat.le_max_right _ _)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))⟩

theorem evlis_stack_reserve_bounds (headReserve tailReserve : Nat) :
    16≤evlisStackReserve headReserve tailReserve ∧
    4+headReserve≤evlisStackReserve headReserve tailReserve ∧
    4+tailReserve≤evlisStackReserve headReserve tailReserve := by
  unfold evlisStackReserve
  exact ⟨Nat.le_max_left _ _,
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _),
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)⟩

theorem evcon_stack_reserve_bounds (predicateReserve bodyReserve : Nat) :
    16≤evconStackReserve predicateReserve bodyReserve ∧
    4+predicateReserve≤evconStackReserve predicateReserve bodyReserve ∧
    bodyReserve≤evconStackReserve predicateReserve bodyReserve := by
  unfold evconStackReserve
  exact ⟨Nat.le_max_left _ _,
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _),
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)⟩

theorem eval_stack_budget_lower {policy : StackPolicy}
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {st out : RuntimeEvalState} {expression environment result : Ptr}
    {events : List BiosEvent} {reserve : Nat}
    (budget : EvalStackBudget policy readerContext printContext st expression environment out result events reserve) :
    16≤reserve := by
  cases budget
  all_goals first | exact Nat.le_refl _ | exact Nat.le_max_left _ _

theorem evlis_stack_budget_lower {policy : StackPolicy}
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {st out : RuntimeEvalState} {arguments environment result : Ptr}
    {events : List BiosEvent} {reserve : Nat}
    (budget : EvlisStackBudget policy readerContext printContext st arguments environment out result events reserve) :
    16≤reserve := by
  cases budget
  all_goals first | exact Nat.le_refl _ | exact Nat.le_max_left _ _

theorem evcon_stack_budget_lower {policy : StackPolicy}
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {st out : RuntimeEvalState} {clauses environment result : Ptr}
    {events : List BiosEvent} {reserve : Nat}
    (budget : EvconStackBudget policy readerContext printContext st clauses environment out result events reserve) :
    16≤reserve := by
  cases budget
  all_goals exact Nat.le_max_left _ _

theorem apply_stack_budget_lower {policy : StackPolicy}
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {st out : RuntimeEvalState} {function arguments environment result : Ptr}
    {events : List BiosEvent} {reserve : Nat}
    (budget : ApplyStackBudget policy readerContext printContext st function arguments environment out result events reserve) :
    16≤reserve := by
  cases budget
  all_goals first | exact Nat.le_refl _ | exact Nat.le_max_left _ _

/-- Whole-run stack room yields child room at its actual entry offset. -/
theorem stack_reserve_child_lower {parent child offset sp : Nat}
    (covered : offset+child≤parent) (lower : 512+parent≤sp) :
    512+child≤sp-offset := by omega

/-- The same arithmetic preserves the terminating name-table byte. -/
theorem stack_reserve_child_frontier {parent child offset sp finish : Nat}
    (covered : offset+child≤parent) (lower : 512+parent≤sp)
    (frontier : finish+1≤sp-parent) : finish+1≤(sp-offset)-child := by omega

theorem stack_reserve_child_atomic {parent child offset sp symbol : Nat}
    (covered : offset+child≤parent) (lower : 512+parent≤sp)
    (atomic : symbol+3<sp-parent) : symbol+3<(sp-offset)-child := by omega

/-- Combine the concrete semantic name frame with the final frontier bound.
The supplied frame is proved from a concrete derivation by the four name
frame theorems; it asserts no intermediate RAM or successful machine state. -/
theorem runtime_name_frame_child_floor {st out : RuntimeEvalState}
    {parent child offset sp : Nat} (frame : RuntimeNameFrame st out)
    (covered : offset+child≤parent) (lower : 512+parent≤sp)
    (finalFrontier : out.finish+1≤sp-parent) : st.finish+1≤(sp-offset)-child := by
  exact stack_reserve_child_frontier covered lower
    (runtime_name_frame_initial_floor frame finalFrontier)

/-- Transport through a proved entry SP equality without 16-bit wraparound.
This theorem does not supply that equality or a child execution. -/
theorem stack_reserve_child_word {before after : State} {parent child offset : Nat}
    (covered : offset+child≤parent) (lower : 512+parent≤(before.regs .sp).toNat)
    (stack : after.regs .sp=before.regs .sp-BitVec.ofNat 16 offset) :
    (after.regs .sp).toNat=(before.regs .sp).toNat-offset ∧
      512+child≤(after.regs .sp).toNat := by
  have difference : (after.regs .sp).toNat=(before.regs .sp).toNat-offset := by
    rw [stack]
    exact word_decrement_toNat (before.regs .sp) offset (by omega)
  refine ⟨difference,?_⟩
  rw [difference]
  exact stack_reserve_child_lower covered lower

end SectorLisp.AssemblyConcrete

#print axioms SectorLisp.AssemblyConcrete.application_stack_reserve_bounds
#print axioms SectorLisp.AssemblyConcrete.evlis_stack_reserve_bounds
#print axioms SectorLisp.AssemblyConcrete.evcon_stack_reserve_bounds
#print axioms SectorLisp.AssemblyConcrete.eval_stack_budget_lower
#print axioms SectorLisp.AssemblyConcrete.evlis_stack_budget_lower
#print axioms SectorLisp.AssemblyConcrete.evcon_stack_budget_lower
#print axioms SectorLisp.AssemblyConcrete.apply_stack_budget_lower
#print axioms SectorLisp.AssemblyConcrete.stack_reserve_child_lower
#print axioms SectorLisp.AssemblyConcrete.stack_reserve_child_frontier
#print axioms SectorLisp.AssemblyConcrete.stack_reserve_child_atomic
#print axioms SectorLisp.AssemblyConcrete.runtime_name_frame_child_floor
#print axioms SectorLisp.AssemblyConcrete.stack_reserve_child_word
