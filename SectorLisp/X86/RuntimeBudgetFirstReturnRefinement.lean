import SectorLisp.X86.RuntimeResourceBudgetEquivalence
import SectorLisp.X86.RuntimeResourceFirstReturnRefinement

namespace SectorLisp.X86

/-- These theorems use the existing RuntimeBudget conditions. Equivalence
with the resource recursor preserves all semantic states, resource bounds,
reserves and effects; no stronger budget or machine success is introduced.
The general reader backward theorem is still an explicit unproved duty.
All sources here remain uncompiled until the owner validates the closure. -/

theorem runtime_eval_budget_first_return_refines
    (readerFirmware : ReaderFirmwareEnvironment) (printFirmware : PrintObservedFirmwareEnvironment)
    {policy : AssemblyConcrete.StackPolicy} {limit : Nat}
    (readerBackward : ReaderUniformObservedRefinement limit)
    {input output : AssemblyConcrete.RuntimeEvalState} {expression environment result : Ptr}
    {events : List BiosEvent} {reserve : Nat}
    (budget : RuntimeEvalBudget policy limit input expression environment output result events reserve) :
    RuntimeEvalFirstReturnGoal input output limit reserve expression environment result events ∧
      RuntimeEvalObservedGoal input output limit reserve expression environment result events :=
  runtime_eval_resource_first_return_refines readerFirmware printFirmware readerBackward
    (runtime_eval_budget_to_resource budget)

theorem runtime_evlis_budget_first_return_refines
    (readerFirmware : ReaderFirmwareEnvironment) (printFirmware : PrintObservedFirmwareEnvironment)
    {policy : AssemblyConcrete.StackPolicy} {limit : Nat}
    (readerBackward : ReaderUniformObservedRefinement limit)
    {input output : AssemblyConcrete.RuntimeEvalState} {arguments environment result : Ptr}
    {events : List BiosEvent} {reserve : Nat}
    (budget : RuntimeEvlisBudget policy limit input arguments environment output result events reserve) :
    RuntimeEvlisFirstReturnGoal input output limit reserve arguments environment result events ∧
      RuntimeEvlisObservedGoal input output limit reserve arguments environment result events :=
  runtime_evlis_resource_first_return_refines readerFirmware printFirmware readerBackward
    (runtime_evlis_budget_to_resource budget)

theorem runtime_evcon_budget_first_return_refines
    (readerFirmware : ReaderFirmwareEnvironment) (printFirmware : PrintObservedFirmwareEnvironment)
    {policy : AssemblyConcrete.StackPolicy} {limit : Nat}
    (readerBackward : ReaderUniformObservedRefinement limit)
    {input output : AssemblyConcrete.RuntimeEvalState} {clauses environment result : Ptr}
    {events : List BiosEvent} {reserve : Nat}
    (budget : RuntimeEvconBudget policy limit input clauses environment output result events reserve) :
    RuntimeEvconFirstReturnGoal input output limit reserve clauses environment result events ∧
      RuntimeEvconObservedGoal input output limit reserve clauses environment result events :=
  runtime_evcon_resource_first_return_refines readerFirmware printFirmware readerBackward
    (runtime_evcon_budget_to_resource budget)

theorem runtime_apply_budget_first_return_refines
    (readerFirmware : ReaderFirmwareEnvironment) (printFirmware : PrintObservedFirmwareEnvironment)
    {policy : AssemblyConcrete.StackPolicy} {limit : Nat}
    (readerBackward : ReaderUniformObservedRefinement limit)
    {input output : AssemblyConcrete.RuntimeEvalState} {function arguments environment result : Ptr}
    {events : List BiosEvent} {reserve : Nat}
    (budget : RuntimeApplyBudget policy limit input function arguments environment output result events reserve) :
    RuntimeApplyFirstReturnGoal input output limit reserve function arguments environment result events ∧
      RuntimeApplyObservedGoal input output limit reserve function arguments environment result events :=
  runtime_apply_resource_first_return_refines readerFirmware printFirmware readerBackward
    (runtime_apply_budget_to_resource budget)

end SectorLisp.X86

#print axioms SectorLisp.X86.runtime_eval_budget_first_return_refines
#print axioms SectorLisp.X86.runtime_evlis_budget_first_return_refines
#print axioms SectorLisp.X86.runtime_evcon_budget_first_return_refines
#print axioms SectorLisp.X86.runtime_apply_budget_first_return_refines
