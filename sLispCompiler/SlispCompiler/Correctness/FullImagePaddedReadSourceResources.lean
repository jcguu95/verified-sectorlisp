/- Pure READ leaf extraction from the complete padded all18 source annotation.
   This supplies actual READ buffer/field premises without a chosen machine
   endpoint or successful child. Aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImagePaddedSourceResourceBudget
set_option autoImplicit false
namespace SectorLisp.X86
open AssemblyConcrete AssemblyPrinter
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

theorem runtime_apply_padded_read_leaf
    {policy : StackPolicy} {limit reserve symbol : Nat}
    {input output : RuntimeEvalState} {arguments environment result : Ptr} {events : List BiosEvent}
    (source : RuntimeApplyPaddedResourceBudget policy limit input (.atom symbol) arguments environment output result events reserve)
    (kind : AssemblyLisp.builtinKind symbol=.read) :
    ∃ p rest, AssemblyLisp.fetch input.eval arguments=some (p,rest) ∧
      ReadStackFits policy readerMachineContext input arguments p environment output result events ∧
      RuntimeReadPaddedLocalBounds input output limit ∧
      reserve=max 16 (policy.readReserve input arguments) := by
  cases source with
  | resolve actual lookup child => rw [kind] at actual;cases actual
  | eq actual fields tailFields => rw [kind] at actual;cases actual
  | cons actual fields tailFields capacity => rw [kind] at actual;cases actual
  | atom actual fields => rw [kind] at actual;cases actual
  | car actual fields object => rw [kind] at actual;cases actual
  | cdr actual fields object => rw [kind] at actual;cases actual
  | read actual fields fits bounds => exact ⟨_,_,fields,fits,bounds,rfl⟩
  | print actual fields fits => rw [kind] at actual;cases actual

/-- Required scalar READ resources are derived from the source leaf and the
    original recursive invariant. World identity and loader limit compatibility
    remain explicit environmental conditions, not machine-success premises. -/
theorem runtime_apply_padded_read_resources
    {policy : StackPolicy} {limit reserve symbol : Nat}
    {input output : RuntimeEvalState} {arguments environment result : Ptr} {events : List BiosEvent}
    (source : RuntimeApplyPaddedResourceBudget policy limit input (.atom symbol) arguments environment output result events reserve)
    (kind : AssemblyLisp.builtinKind symbol=.read)
    (invariant : RuntimeRecursiveInvariant input) :
    output.eval.data.next<8192 ∧ output.finish≤limit ∧
    32768+4*output.eval.data.next+input.eval.world.keys.length+1≤65528 ∧
    (∀ atom car cdr,input.eval.atomicFields atom=some (car,cdr) → atom+3<input.finish) ∧
    policy.readReserve input arguments≤reserve ∧
    AssemblyConcrete.Apply readerMachineContext ⟨0,2⟩ input (.atom symbol) arguments environment output result events := by
  obtain ⟨p,rest,fields,fits,bounds,reserveEq⟩ := runtime_apply_padded_read_leaf source kind
  exact ⟨bounds.original.heap,bounds.original.within,bounds.padding,invariant.fieldsBefore,
    by rw [reserveEq];exact Nat.le_max_right _ _,
    runtime_apply_resource_budget_semantics (runtime_apply_padded_resource_budget_erases source)⟩

/-- Each of the four strengthened relations retains the original source
    result, observations, caller environment and reserve under erasure. -/
theorem runtime_eval_padded_resource_budget_semantics {policy : StackPolicy} {limit reserve : Nat}
    {input output : RuntimeEvalState} {expression environment result : Ptr} {events : List BiosEvent}
    (source : RuntimeEvalPaddedResourceBudget policy limit input expression environment output result events reserve) :
    AssemblyConcrete.Eval readerMachineContext ⟨0,2⟩ input expression environment output result events :=
  runtime_eval_resource_budget_semantics (runtime_eval_padded_resource_budget_erases source)

theorem runtime_evlis_padded_resource_budget_semantics {policy : StackPolicy} {limit reserve : Nat}
    {input output : RuntimeEvalState} {arguments environment result : Ptr} {events : List BiosEvent}
    (source : RuntimeEvlisPaddedResourceBudget policy limit input arguments environment output result events reserve) :
    AssemblyConcrete.Evlis readerMachineContext ⟨0,2⟩ input arguments environment output result events :=
  runtime_evlis_resource_budget_semantics (runtime_evlis_padded_resource_budget_erases source)

theorem runtime_evcon_padded_resource_budget_semantics {policy : StackPolicy} {limit reserve : Nat}
    {input output : RuntimeEvalState} {clauses environment result : Ptr} {events : List BiosEvent}
    (source : RuntimeEvconPaddedResourceBudget policy limit input clauses environment output result events reserve) :
    AssemblyConcrete.Evcon readerMachineContext ⟨0,2⟩ input clauses environment output result events :=
  runtime_evcon_resource_budget_semantics (runtime_evcon_padded_resource_budget_erases source)

theorem runtime_apply_padded_resource_budget_semantics {policy : StackPolicy} {limit reserve : Nat}
    {input output : RuntimeEvalState} {function arguments environment result : Ptr} {events : List BiosEvent}
    (source : RuntimeApplyPaddedResourceBudget policy limit input function arguments environment output result events reserve) :
    AssemblyConcrete.Apply readerMachineContext ⟨0,2⟩ input function arguments environment output result events :=
  runtime_apply_resource_budget_semantics (runtime_apply_padded_resource_budget_erases source)
end SectorLisp.X86
#print axioms SectorLisp.X86.runtime_apply_padded_read_leaf
#print axioms SectorLisp.X86.runtime_apply_padded_read_resources
#print axioms SectorLisp.X86.runtime_eval_padded_resource_budget_semantics
#print axioms SectorLisp.X86.runtime_evlis_padded_resource_budget_semantics
#print axioms SectorLisp.X86.runtime_evcon_padded_resource_budget_semantics
#print axioms SectorLisp.X86.runtime_apply_padded_resource_budget_semantics
