import SectorLisp.X86.AdmittedPureResourceKernelCheck

namespace SectorLisp.X86.FirmwareAdmittedPrimitiveConstructorDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft

/- NONIMPORT / SOURCE_ONLY. These are the five exact original primitive
constructor-handler interfaces of RuntimeApplyResourceBudget. Their original
fetches, CONS capacity, outputs, empty events and reserve16 are retained.
The common pure resource goal-pair provider must first be kernel checked.
No recursive, READ or PRINT handler is discharged by these five interfaces. -/

theorem runtime_apply_resource_eq_constructor_original_goals
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {policy : AssemblyConcrete.StackPolicy} {input : AssemblyConcrete.RuntimeEvalState}
    {limit symbol : Nat} {arguments environment : Ptr} {p tail q rest : Ptr}
    (kind : AssemblyLisp.builtinKind symbol = .eq)
    (first : AssemblyLisp.fetch input.eval arguments = some (p,tail))
    (second : AssemblyLisp.fetch input.eval tail = some (q,rest)) :
    AdmittedRuntimeApplyFirstReturnGoal Compatible Protected
        input input limit 16 (.atom symbol) arguments environment (AssemblyLisp.eqResult p q) [] ∧
      AdmittedRuntimeApplyObservedGoal Compatible Protected
        input input limit 16 (.atom symbol) arguments environment (AssemblyLisp.eqResult p q) [] := by
  exact FirmwareAdmittedPureResourceDraft.compatible_runtime_apply_pure_resource_original_goal_pair
    (policy := policy) transport (RuntimeApplyResourceBudget.eq kind first second)
    (by rw [kind]; decide) (by rw [kind]; decide) (by rw [kind]; decide)

theorem runtime_apply_resource_cons_constructor_original_goals
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {policy : AssemblyConcrete.StackPolicy} {input : AssemblyConcrete.RuntimeEvalState}
    {limit symbol : Nat} {arguments environment : Ptr} {p tail q rest : Ptr}
    (kind : AssemblyLisp.builtinKind symbol = .cons)
    (first : AssemblyLisp.fetch input.eval arguments = some (p,tail))
    (second : AssemblyLisp.fetch input.eval tail = some (q,rest))
    (capacity : input.eval.data.next+1<8192) :
    AdmittedRuntimeApplyFirstReturnGoal Compatible Protected
        input (AssemblyConcrete.runtimeAlloc input p q) limit 16 (.atom symbol) arguments environment (.cell input.eval.data.next) [] ∧
      AdmittedRuntimeApplyObservedGoal Compatible Protected
        input (AssemblyConcrete.runtimeAlloc input p q) limit 16 (.atom symbol) arguments environment (.cell input.eval.data.next) [] := by
  exact FirmwareAdmittedPureResourceDraft.compatible_runtime_apply_pure_resource_original_goal_pair
    (policy := policy) transport (RuntimeApplyResourceBudget.cons kind first second capacity)
    (by rw [kind]; decide) (by rw [kind]; decide) (by rw [kind]; decide)

theorem runtime_apply_resource_atom_constructor_original_goals
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {policy : AssemblyConcrete.StackPolicy} {input : AssemblyConcrete.RuntimeEvalState}
    {limit symbol : Nat} {arguments environment : Ptr} {p rest : Ptr}
    (kind : AssemblyLisp.builtinKind symbol = .atom)
    (first : AssemblyLisp.fetch input.eval arguments = some (p,rest)) :
    AdmittedRuntimeApplyFirstReturnGoal Compatible Protected
        input input limit 16 (.atom symbol) arguments environment (AssemblyLisp.atomResult p) [] ∧
      AdmittedRuntimeApplyObservedGoal Compatible Protected
        input input limit 16 (.atom symbol) arguments environment (AssemblyLisp.atomResult p) [] := by
  exact FirmwareAdmittedPureResourceDraft.compatible_runtime_apply_pure_resource_original_goal_pair
    (policy := policy) transport (RuntimeApplyResourceBudget.atom kind first)
    (by rw [kind]; decide) (by rw [kind]; decide) (by rw [kind]; decide)

theorem runtime_apply_resource_car_constructor_original_goals
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {policy : AssemblyConcrete.StackPolicy} {input : AssemblyConcrete.RuntimeEvalState}
    {limit symbol : Nat} {arguments environment : Ptr} {p rest x y : Ptr}
    (kind : AssemblyLisp.builtinKind symbol = .car)
    (first : AssemblyLisp.fetch input.eval arguments = some (p,rest))
    (second : AssemblyLisp.fetch input.eval p = some (x,y)) :
    AdmittedRuntimeApplyFirstReturnGoal Compatible Protected
        input input limit 16 (.atom symbol) arguments environment x [] ∧
      AdmittedRuntimeApplyObservedGoal Compatible Protected
        input input limit 16 (.atom symbol) arguments environment x [] := by
  exact FirmwareAdmittedPureResourceDraft.compatible_runtime_apply_pure_resource_original_goal_pair
    (policy := policy) transport (RuntimeApplyResourceBudget.car kind first second)
    (by rw [kind]; decide) (by rw [kind]; decide) (by rw [kind]; decide)

theorem runtime_apply_resource_cdr_constructor_original_goals
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {policy : AssemblyConcrete.StackPolicy} {input : AssemblyConcrete.RuntimeEvalState}
    {limit symbol : Nat} {arguments environment : Ptr} {p rest x y : Ptr}
    (kind : AssemblyLisp.builtinKind symbol = .cdr)
    (first : AssemblyLisp.fetch input.eval arguments = some (p,rest))
    (second : AssemblyLisp.fetch input.eval p = some (x,y)) :
    AdmittedRuntimeApplyFirstReturnGoal Compatible Protected
        input input limit 16 (.atom symbol) arguments environment y [] ∧
      AdmittedRuntimeApplyObservedGoal Compatible Protected
        input input limit 16 (.atom symbol) arguments environment y [] := by
  exact FirmwareAdmittedPureResourceDraft.compatible_runtime_apply_pure_resource_original_goal_pair
    (policy := policy) transport (RuntimeApplyResourceBudget.cdr kind first second)
    (by rw [kind]; decide) (by rw [kind]; decide) (by rw [kind]; decide)

end SectorLisp.X86.FirmwareAdmittedPrimitiveConstructorDraft

#print axioms SectorLisp.X86.FirmwareAdmittedPrimitiveConstructorDraft.runtime_apply_resource_eq_constructor_original_goals
#print axioms SectorLisp.X86.FirmwareAdmittedPrimitiveConstructorDraft.runtime_apply_resource_cons_constructor_original_goals
#print axioms SectorLisp.X86.FirmwareAdmittedPrimitiveConstructorDraft.runtime_apply_resource_atom_constructor_original_goals
#print axioms SectorLisp.X86.FirmwareAdmittedPrimitiveConstructorDraft.runtime_apply_resource_car_constructor_original_goals
#print axioms SectorLisp.X86.FirmwareAdmittedPrimitiveConstructorDraft.runtime_apply_resource_cdr_constructor_original_goals
