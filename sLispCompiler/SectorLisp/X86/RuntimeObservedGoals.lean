import SectorLisp.X86.RuntimeRecursiveInvariant
import SectorLisp.X86.RuntimeUniformPrintObserved
import SectorLisp.X86.EvlisRemainder

namespace SectorLisp.X86

open AssemblyConcrete AssemblyPrinter

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- The universal actual first-return goal for Eval. Each initial uniform
entry and semantic invariant is followed by an unrestricted observed count,
endpoint, world and events. Full caller/heap/cache/name/spare representation,
exact events/world and both machine execution models are conclusions. Child
completion, a desired output, and a chosen AF/count are not input resources. -/
def RuntimeEvalObservedGoal (input output : RuntimeEvalState) (limit reserve : Nat)
    (expression environment result : Ptr) (events : List BiosEvent) : Prop :=
  ∀ before : State, RuntimeEvalEntry input before limit reserve expression environment →
    RuntimeRecursiveInvariant input →
    ∀ (count : Nat) (actual : State) (next : BiosWorld) (actualEvents : List BiosEvent),
      BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        count before actual input.eval.world next actualEvents →
      EvalProcedurePost input.eval output.eval before actual result ∧ RuntimeSpareRep output actual limit ∧
      actualEvents=events ∧ next=output.eval.world ∧ ArchitectureCore.Steps count before actual ∧
      BiosExecution count before actual input.eval.world next actualEvents

/-- The universal actual first-return goal for Evlis. Each initial uniform
entry and semantic invariant is followed by an unrestricted observed count,
endpoint, world and events. Full caller/heap/cache/name/spare representation,
exact events/world and both machine execution models are conclusions. Child
completion, a desired output, and a chosen AF/count are not input resources. -/
def RuntimeEvlisObservedGoal (input output : RuntimeEvalState) (limit reserve : Nat)
    (arguments environment result : Ptr) (events : List BiosEvent) : Prop :=
  ∀ before : State, RuntimeEvlisEntry input before limit reserve arguments environment →
    RuntimeRecursiveInvariant input →
    ∀ (count : Nat) (actual : State) (next : BiosWorld) (actualEvents : List BiosEvent),
      BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        count before actual input.eval.world next actualEvents →
      EvlisProcedurePost input.eval output.eval before actual result ∧ RuntimeSpareRep output actual limit ∧
      actualEvents=events ∧ next=output.eval.world ∧ ArchitectureCore.Steps count before actual ∧
      BiosExecution count before actual input.eval.world next actualEvents

/-- The universal actual first-return goal for Evcon. Each initial uniform
entry and semantic invariant is followed by an unrestricted observed count,
endpoint, world and events. Full caller/heap/cache/name/spare representation,
exact events/world and both machine execution models are conclusions. Child
completion, a desired output, and a chosen AF/count are not input resources. -/
def RuntimeEvconObservedGoal (input output : RuntimeEvalState) (limit reserve : Nat)
    (clauses environment result : Ptr) (events : List BiosEvent) : Prop :=
  ∀ before : State, RuntimeEvconEntry input before limit reserve clauses environment →
    RuntimeRecursiveInvariant input →
    ∀ (count : Nat) (actual : State) (next : BiosWorld) (actualEvents : List BiosEvent),
      BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        count before actual input.eval.world next actualEvents →
      EvalProcedurePost input.eval output.eval before actual result ∧ RuntimeSpareRep output actual limit ∧
      actualEvents=events ∧ next=output.eval.world ∧ ArchitectureCore.Steps count before actual ∧
      BiosExecution count before actual input.eval.world next actualEvents

/-- The universal actual first-return goal for Apply. Each initial uniform
entry and semantic invariant is followed by an unrestricted observed count,
endpoint, world and events. Full caller/heap/cache/name/spare representation,
exact events/world and both machine execution models are conclusions. Child
completion, a desired output, and a chosen AF/count are not input resources. -/
def RuntimeApplyObservedGoal (input output : RuntimeEvalState) (limit reserve : Nat)
    (function arguments environment result : Ptr) (events : List BiosEvent) : Prop :=
  ∀ before : State, RuntimeApplyEntry input before limit reserve function arguments environment →
    RuntimeRecursiveInvariant input →
    ∀ (count : Nat) (actual : State) (next : BiosWorld) (actualEvents : List BiosEvent),
      BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        count before actual input.eval.world next actualEvents →
      ApplyProcedurePost input.eval output.eval before actual result ∧ RuntimeSpareRep output actual limit ∧
      actualEvents=events ∧ next=output.eval.world ∧ ArchitectureCore.Steps count before actual ∧
      BiosExecution count before actual input.eval.world next actualEvents

private theorem observed_goal_print_symbol {symbol : Nat} (kind : AssemblyLisp.builtinKind symbol=.print) : symbol=28 := by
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

/-- The complete PRINT leaf discharges the universal Apply backward goal
at the exact policy allowance. Recursive invariants are threaded uniformly;
all printer machine IHs were already discharged by semantic induction. -/
theorem runtime_apply_print_observed_goal (firmware : PrintFirmwareAssumptions)
    {policy : StackPolicy} {semantic output : RuntimeEvalState} {limit : Nat}
    {arguments first rest environment result : Ptr} {events : List BiosEvent}
    (fits : PrintStackFits policy ⟨0,2⟩ semantic arguments first environment output result events)
    (fetched : AssemblyLisp.fetch semantic.eval arguments=some (first,rest)) :
    RuntimeApplyObservedGoal semantic output limit (max 16 (policy.printReserve semantic arguments))
      (.atom 28) arguments environment result events := by
  intro before parent invariant count actual next actualEvents observed
  obtain ⟨post,rep,eventSound,worldEq,cpu,bios,meaning⟩ :=
    apply_uniform_runtime_print_stack_fits_observed_first_return firmware (readerContext := readerMachineContext)
      parent fits fetched observed
  exact ⟨post,rep,eventSound,worldEq,cpu,bios⟩

/-- The actual PRINT builtin kind determines raw symbol28. This is the
universal backward leaf with the same binders as the PRINT constructor of
RuntimeApplyBudget, ready for its eighteen-case mutual semantic recursor. -/
theorem runtime_apply_print_kind_observed_goal (firmware : PrintFirmwareAssumptions)
    {policy : StackPolicy} {semantic output : RuntimeEvalState} {limit symbol : Nat}
    {arguments first rest environment result : Ptr} {events : List BiosEvent}
    (kind : AssemblyLisp.builtinKind symbol=.print)
    (fetched : AssemblyLisp.fetch semantic.eval arguments=some (first,rest))
    (fits : PrintStackFits policy ⟨0,2⟩ semantic arguments first environment output result events) :
    RuntimeApplyObservedGoal semantic output limit (max 16 (policy.printReserve semantic arguments))
      (.atom symbol) arguments environment result events := by
  have symbolEq := observed_goal_print_symbol kind
  subst symbol
  exact runtime_apply_print_observed_goal firmware fits fetched

end SectorLisp.X86

#print axioms SectorLisp.X86.RuntimeEvalObservedGoal
#print axioms SectorLisp.X86.RuntimeEvlisObservedGoal
#print axioms SectorLisp.X86.RuntimeEvconObservedGoal
#print axioms SectorLisp.X86.RuntimeApplyObservedGoal
#print axioms SectorLisp.X86.runtime_apply_print_observed_goal
#print axioms SectorLisp.X86.runtime_apply_print_kind_observed_goal
