import SectorLisp.X86.RuntimeBudgetFirstReturnRefinement
import SectorLisp.X86.ReaderUniformObservedRefinement

namespace SectorLisp.X86

/-- The original RuntimeBudget supplies the same finite resources and effects.
The actual reader mutual induction now discharges the former uniform reader
machine obligation internally. Only the independent reader and PRINT BIOS
contracts remain environment inputs; no child machine correctness is assumed.
All proof sources remain uncompiled pending owner kernel validation. -/

theorem runtime_eval_budget_reader_closed_first_return_refines
    (readerFirmware : ReaderFirmwareEnvironment) (printFirmware : PrintObservedFirmwareEnvironment)
    {policy : AssemblyConcrete.StackPolicy} {limit : Nat}
    {input output : AssemblyConcrete.RuntimeEvalState} {expression environment result : Ptr}
    {events : List BiosEvent} {reserve : Nat}
    (budget : RuntimeEvalBudget policy limit input expression environment output result events reserve) :
    RuntimeEvalFirstReturnGoal input output limit reserve expression environment result events ∧
      RuntimeEvalObservedGoal input output limit reserve expression environment result events :=
  runtime_eval_budget_first_return_refines readerFirmware printFirmware
    (reader_uniform_observed_refinement readerFirmware limit) budget

theorem runtime_evlis_budget_reader_closed_first_return_refines
    (readerFirmware : ReaderFirmwareEnvironment) (printFirmware : PrintObservedFirmwareEnvironment)
    {policy : AssemblyConcrete.StackPolicy} {limit : Nat}
    {input output : AssemblyConcrete.RuntimeEvalState} {arguments environment result : Ptr}
    {events : List BiosEvent} {reserve : Nat}
    (budget : RuntimeEvlisBudget policy limit input arguments environment output result events reserve) :
    RuntimeEvlisFirstReturnGoal input output limit reserve arguments environment result events ∧
      RuntimeEvlisObservedGoal input output limit reserve arguments environment result events :=
  runtime_evlis_budget_first_return_refines readerFirmware printFirmware
    (reader_uniform_observed_refinement readerFirmware limit) budget

theorem runtime_evcon_budget_reader_closed_first_return_refines
    (readerFirmware : ReaderFirmwareEnvironment) (printFirmware : PrintObservedFirmwareEnvironment)
    {policy : AssemblyConcrete.StackPolicy} {limit : Nat}
    {input output : AssemblyConcrete.RuntimeEvalState} {clauses environment result : Ptr}
    {events : List BiosEvent} {reserve : Nat}
    (budget : RuntimeEvconBudget policy limit input clauses environment output result events reserve) :
    RuntimeEvconFirstReturnGoal input output limit reserve clauses environment result events ∧
      RuntimeEvconObservedGoal input output limit reserve clauses environment result events :=
  runtime_evcon_budget_first_return_refines readerFirmware printFirmware
    (reader_uniform_observed_refinement readerFirmware limit) budget

theorem runtime_apply_budget_reader_closed_first_return_refines
    (readerFirmware : ReaderFirmwareEnvironment) (printFirmware : PrintObservedFirmwareEnvironment)
    {policy : AssemblyConcrete.StackPolicy} {limit : Nat}
    {input output : AssemblyConcrete.RuntimeEvalState} {function arguments environment result : Ptr}
    {events : List BiosEvent} {reserve : Nat}
    (budget : RuntimeApplyBudget policy limit input function arguments environment output result events reserve) :
    RuntimeApplyFirstReturnGoal input output limit reserve function arguments environment result events ∧
      RuntimeApplyObservedGoal input output limit reserve function arguments environment result events :=
  runtime_apply_budget_first_return_refines readerFirmware printFirmware
    (reader_uniform_observed_refinement readerFirmware limit) budget

end SectorLisp.X86

#print axioms SectorLisp.X86.runtime_eval_budget_reader_closed_first_return_refines
#print axioms SectorLisp.X86.runtime_evlis_budget_reader_closed_first_return_refines
#print axioms SectorLisp.X86.runtime_evcon_budget_reader_closed_first_return_refines
#print axioms SectorLisp.X86.runtime_apply_budget_reader_closed_first_return_refines
