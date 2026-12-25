import SectorLisp.X86.RuntimeUniformPrintObserved
import SectorLisp.X86.RuntimeObservedGoals
import SectorLisp.X86.RuntimeCarFirstReturnRefinement

namespace SectorLisp.X86

open AssemblyConcrete AssemblyPrinter

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

private theorem print_first_return_symbol {symbol : Nat}
    (kind : AssemblyLisp.builtinKind symbol=.print) : symbol=28 := by
  unfold AssemblyLisp.builtinKind at kind
  split at kind
  · cases kind
  · split at kind
    · cases kind
    · split at kind
      · assumption
      · split at kind
        · cases kind
        · split at kind
          · cases kind
          · split at kind
            · cases kind
            · split at kind <;> cases kind

/-- The finite PRINT stack certificate and explicit firmware availability
produce an actual first return from every common initial Apply entry. The
certificate reserve is covered by the exact max16 policy allowance. Original
caller, full spare representation, output world/events and both execution
models are conclusions of the existing uniform machine theorem. -/
theorem runtime_apply_print_first_return_goal (firmware : PrintObservedFirmwareEnvironment)
    {policy : StackPolicy} {semantic output : RuntimeEvalState} {limit : Nat}
    {arguments first rest environment result : Ptr} {events : List BiosEvent}
    (fits : PrintStackFits policy ⟨0,2⟩ semantic arguments first environment output result events)
    (fetched : AssemblyLisp.fetch semantic.eval arguments=some (first,rest)) :
    RuntimeApplyFirstReturnGoal semantic output limit (max 16 (policy.printReserve semantic arguments))
      (.atom 28) arguments environment result events := by
  intro before parent invariant
  obtain ⟨reserve,certificate,bounded⟩ := fits
  obtain ⟨count,actual,firstTrace,post,spare,cpu,bios,meaning,allObserved⟩ :=
    apply_uniform_runtime_print_first_return_refines firmware (readerContext := readerMachineContext)
      parent certificate (Nat.le_trans bounded (Nat.le_max_right _ _)) fetched
  exact ⟨count,actual,firstTrace,post,spare,cpu,bios⟩

/-- PRINT supplies both common machine goals under one semantic fitting
condition and one firmware environment. Availability constructs the return;
firmware preservation proves every arbitrary observed return. No recursive
machine IH, selected child endpoint or fixed firmware count is a premise. -/
theorem runtime_apply_print_first_return_refines (firmware : PrintObservedFirmwareEnvironment)
    {policy : StackPolicy} {semantic output : RuntimeEvalState} {limit : Nat}
    {arguments first rest environment result : Ptr} {events : List BiosEvent}
    (fits : PrintStackFits policy ⟨0,2⟩ semantic arguments first environment output result events)
    (fetched : AssemblyLisp.fetch semantic.eval arguments=some (first,rest)) :
    RuntimeApplyFirstReturnGoal semantic output limit (max 16 (policy.printReserve semantic arguments))
      (.atom 28) arguments environment result events ∧
      RuntimeApplyObservedGoal semantic output limit (max 16 (policy.printReserve semantic arguments))
        (.atom 28) arguments environment result events :=
  ⟨runtime_apply_print_first_return_goal firmware fits fetched,
    runtime_apply_print_observed_goal firmware.preservation fits fetched⟩

/-- The actual PRINT builtin kind forces symbol28 before constructing the
common first-return goal. Binders follow the PRINT RuntimeApplyBudget case:
kind, actual source arguments fetch, and semantic PrintStackFits certificate. -/
theorem runtime_apply_print_kind_first_return_goal (firmware : PrintObservedFirmwareEnvironment)
    {policy : StackPolicy} {semantic output : RuntimeEvalState} {limit symbol : Nat}
    {arguments first rest environment result : Ptr} {events : List BiosEvent}
    (kind : AssemblyLisp.builtinKind symbol=.print)
    (fetched : AssemblyLisp.fetch semantic.eval arguments=some (first,rest))
    (fits : PrintStackFits policy ⟨0,2⟩ semantic arguments first environment output result events) :
    RuntimeApplyFirstReturnGoal semantic output limit (max 16 (policy.printReserve semantic arguments))
      (.atom symbol) arguments environment result events := by
  have symbolEq := print_first_return_symbol kind
  subst symbol
  exact runtime_apply_print_first_return_goal firmware fits fetched

/-- The PRINT constructor's paired common first-return and observed goals
are ready for the complete mutual resource-budget recursor. Primitive firmware
availability/preservation remain explicit. This leaf does not itself establish
the full evaluator, collector or fixed-binary refinement. -/
theorem runtime_apply_print_kind_first_return_refines (firmware : PrintObservedFirmwareEnvironment)
    {policy : StackPolicy} {semantic output : RuntimeEvalState} {limit symbol : Nat}
    {arguments first rest environment result : Ptr} {events : List BiosEvent}
    (kind : AssemblyLisp.builtinKind symbol=.print)
    (fetched : AssemblyLisp.fetch semantic.eval arguments=some (first,rest))
    (fits : PrintStackFits policy ⟨0,2⟩ semantic arguments first environment output result events) :
    RuntimeApplyFirstReturnGoal semantic output limit (max 16 (policy.printReserve semantic arguments))
      (.atom symbol) arguments environment result events ∧
      RuntimeApplyObservedGoal semantic output limit (max 16 (policy.printReserve semantic arguments))
        (.atom symbol) arguments environment result events :=
  ⟨runtime_apply_print_kind_first_return_goal firmware kind fetched fits,
    runtime_apply_print_kind_observed_goal firmware.preservation kind fetched fits⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.runtime_apply_print_first_return_goal
#print axioms SectorLisp.X86.runtime_apply_print_first_return_refines
#print axioms SectorLisp.X86.runtime_apply_print_kind_first_return_goal
#print axioms SectorLisp.X86.runtime_apply_print_kind_first_return_refines
