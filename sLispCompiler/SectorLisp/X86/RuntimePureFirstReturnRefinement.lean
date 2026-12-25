import SectorLisp.X86.RuntimeAtomFirstReturnRefinement
import SectorLisp.X86.RuntimeCarFirstReturnRefinement
import SectorLisp.X86.RuntimeCdrFirstReturnRefinement
import SectorLisp.X86.RuntimeEqFirstReturnRefinement
import SectorLisp.X86.RuntimeConsFirstReturnRefinement
import SectorLisp.AssemblyConcreteEval

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- The existing full concrete Apply derivation discharges all five pure
primitive cases into the same actual first-return existence/universal goals.
Semantic constructors supply the current argument reads and exact output.
Only CONS needs an additional one-cell allocation capacity; other cases retain
their original resources. Recursive resolution and concrete I/O remain their
own constructor obligations in the full evaluator proof. No child machine
completion, selected count/AF or successful primitive endpoint is assumed. -/
theorem runtime_apply_pure_derivation_first_return_refines
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {input output : AssemblyConcrete.RuntimeEvalState} {limit reserve symbol : Nat}
    {arguments environment result : Ptr} {events : List BiosEvent}
    (derivation : AssemblyConcrete.Apply readerContext printContext input (.atom symbol) arguments environment output result events)
    (notResolve : AssemblyLisp.builtinKind symbol≠.resolve)
    (notRead : AssemblyLisp.builtinKind symbol≠.read)
    (notPrint : AssemblyLisp.builtinKind symbol≠.print)
    (allocation : AssemblyLisp.builtinKind symbol=.cons → input.eval.data.next+1<8192) :
    RuntimeApplyFirstReturnGoal input output limit reserve (.atom symbol) arguments environment result events ∧
      RuntimeApplyObservedGoal input output limit reserve (.atom symbol) arguments environment result events := by
  cases derivation with
  | resolve kind association recursive => exact False.elim (notResolve kind)
  | eq kind first second => exact runtime_apply_eq_first_return_refines kind first second
  | cons kind first second =>
    exact runtime_apply_cons_first_return_refines readerContext printContext kind first second (allocation kind)
  | atom kind first => exact runtime_apply_atom_first_return_refines kind first
  | car kind first field => exact runtime_apply_car_first_return_refines kind first field
  | cdr kind first field => exact runtime_apply_cdr_first_return_refines kind first field
  | read kind fetched effect => exact False.elim (notRead kind)
  | print kind fetched effect => exact False.elim (notPrint kind)

/-- Constructive existence projection uses the original semantic derivation
rather than a replacement primitive relation or desired callee trace. -/
theorem runtime_apply_pure_derivation_first_return_goal
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {input output : AssemblyConcrete.RuntimeEvalState} {limit reserve symbol : Nat}
    {arguments environment result : Ptr} {events : List BiosEvent}
    (derivation : AssemblyConcrete.Apply readerContext printContext input (.atom symbol) arguments environment output result events)
    (notResolve : AssemblyLisp.builtinKind symbol≠.resolve)
    (notRead : AssemblyLisp.builtinKind symbol≠.read)
    (notPrint : AssemblyLisp.builtinKind symbol≠.print)
    (allocation : AssemblyLisp.builtinKind symbol=.cons → input.eval.data.next+1<8192) :
    RuntimeApplyFirstReturnGoal input output limit reserve (.atom symbol) arguments environment result events :=
  (runtime_apply_pure_derivation_first_return_refines derivation notResolve notRead notPrint allocation).1

/-- Every actual first return meets the complete common Apply post under
identical initial representation, invariant and resources. -/
theorem runtime_apply_pure_derivation_observed_goal
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {input output : AssemblyConcrete.RuntimeEvalState} {limit reserve symbol : Nat}
    {arguments environment result : Ptr} {events : List BiosEvent}
    (derivation : AssemblyConcrete.Apply readerContext printContext input (.atom symbol) arguments environment output result events)
    (notResolve : AssemblyLisp.builtinKind symbol≠.resolve)
    (notRead : AssemblyLisp.builtinKind symbol≠.read)
    (notPrint : AssemblyLisp.builtinKind symbol≠.print)
    (allocation : AssemblyLisp.builtinKind symbol=.cons → input.eval.data.next+1<8192) :
    RuntimeApplyObservedGoal input output limit reserve (.atom symbol) arguments environment result events :=
  (runtime_apply_pure_derivation_first_return_refines derivation notResolve notRead notPrint allocation).2

/-- The same concrete primitive derivation and arbitrary operational first
return derive the original instruction-count table: ATOM10, CAR14, CDR17,
EQ21, CONS23. Neither matching count nor independent flag choices are input
premises. CONS layout is derived from its represented current operand reads. -/
theorem runtime_apply_pure_derivation_observed_count
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {input output : AssemblyConcrete.RuntimeEvalState} {limit reserve symbol count : Nat}
    {before actual : State} {arguments environment result : Ptr}
    {events actualEvents : List BiosEvent} {after : BiosWorld}
    (derivation : AssemblyConcrete.Apply readerContext printContext input (.atom symbol) arguments environment output result events)
    (notResolve : AssemblyLisp.builtinKind symbol≠.resolve)
    (notRead : AssemblyLisp.builtinKind symbol≠.read)
    (notPrint : AssemblyLisp.builtinKind symbol≠.print)
    (allocation : AssemblyLisp.builtinKind symbol=.cons → input.eval.data.next+1<8192)
    (parent : RuntimeApplyEntry input before limit reserve (.atom symbol) arguments environment)
    (invariant : RuntimeRecursiveInvariant input)
    (observed : BiosExecutionUntil
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before actual input.eval.world after actualEvents) :
    count=pureApplyInstructionCount symbol := by
  cases derivation with
  | resolve kind association recursive => exact False.elim (notResolve kind)
  | eq kind first second =>
    obtain ⟨_,_,_,sameCount,_,_,_,_,_⟩ :=
      apply_eq_observed_first_return parent.functionWord kind parent.code parent.entry parent.room.upper observed
    simpa only [pureApplyInstructionCount,kind] using sameCount
  | cons kind first second =>
    have lower : 512≤(before.regs .sp).toNat := by have bound := parent.room.lower; omega
    obtain ⟨_,sameCount,_,_,_,_,_⟩ :=
      apply_cons_observed_first_return parent.representation.runtime.evaluation first second kind
        parent.functionWord parent.argumentsWord (allocation kind) parent.bx parent.cs parent.ss lower parent.room.upper
        parent.code parent.entry observed
    simpa only [pureApplyInstructionCount,kind] using sameCount
  | atom kind first =>
    have sameTag := (pure_builtin_singleton_tags symbol).1 kind
    subst symbol
    obtain ⟨_,_,_,sameCount,_,_,_,_,_⟩ :=
      apply_atom_observed_first_return parent.functionWord parent.code parent.entry parent.room.upper observed
    simpa only [pureApplyInstructionCount,kind] using sameCount
  | car kind first field =>
    have sameTag := (pure_builtin_singleton_tags symbol).2 kind
    subst symbol
    obtain ⟨_,sameCount,_,_,_,_,_⟩ :=
      apply_car_observed_first_return parent.functionWord parent.code parent.entry parent.room.upper observed
    simpa only [pureApplyInstructionCount,kind] using sameCount
  | cdr kind first field =>
    obtain ⟨_,sameCount,_,_,_,_,_⟩ :=
      apply_cdr_observed_first_return parent.functionWord kind parent.code parent.entry parent.room.upper observed
    simpa only [pureApplyInstructionCount,kind] using sameCount
  | read kind fetched effect => exact False.elim (notRead kind)
  | print kind fetched effect => exact False.elim (notPrint kind)

end SectorLisp.X86

#print axioms SectorLisp.X86.runtime_apply_pure_derivation_first_return_refines
#print axioms SectorLisp.X86.runtime_apply_pure_derivation_first_return_goal
#print axioms SectorLisp.X86.runtime_apply_pure_derivation_observed_goal
#print axioms SectorLisp.X86.runtime_apply_pure_derivation_observed_count
