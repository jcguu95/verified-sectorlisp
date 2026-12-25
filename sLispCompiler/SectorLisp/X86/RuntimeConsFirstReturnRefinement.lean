import SectorLisp.X86.ApplyConsObservedFirstReturn
import SectorLisp.X86.RuntimeCarFirstReturnRefinement

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- The existing real CONS23 trace and full allocation post construct a first
return under the same common entry/invariant. Initial one-cell capacity is
explicit; actual stores update the heap while retaining names/cache/spare.
No observed completion, desired machine output or recursive child is assumed. -/
theorem runtime_apply_cons_first_return (readerContext : AssemblyReader.ReaderContext)
    (printContext : AssemblyPrinter.PrintContext) {semantic : AssemblyConcrete.RuntimeEvalState} {limit reserve symbol : Nat}
    {arguments p tail q rest environment : Ptr} {before : State}
    (parent : RuntimeApplyEntry semantic before limit reserve (.atom symbol) arguments environment)
    (invariant : RuntimeRecursiveInvariant semantic)
    (kind : AssemblyLisp.builtinKind symbol=.cons)
    (first : AssemblyLisp.fetch semantic.eval arguments=some (p,tail))
    (second : AssemblyLisp.fetch semantic.eval tail=some (q,rest))
    (capacity : semantic.eval.data.next+1<8192) :
    ∃ actual : State,
      BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        23 before actual semantic.eval.world (AssemblyConcrete.runtimeAlloc semantic p q).eval.world [] ∧
      ApplyProcedurePost semantic.eval (AssemblyConcrete.runtimeAlloc semantic p q).eval before actual (.cell semantic.eval.data.next) ∧
      RuntimeSpareRep (AssemblyConcrete.runtimeAlloc semantic p q) actual limit ∧ ArchitectureCore.Steps 23 before actual ∧
      BiosExecution 23 before actual semantic.eval.world (AssemblyConcrete.runtimeAlloc semantic p q).eval.world [] := by
  let expected := cons6 (binaryBuiltinEntryRun (builtinHeader4 (applyDispatch false before)))
  have finite := apply_uniform_runtime_cons_bios (readerContext := readerContext) (printContext := printContext)
    parent first second kind capacity
  have raw : BiosExecution 23 before expected semantic.eval.world semantic.eval.world [] := finite.1
  have fullPost : ApplyProcedurePost semantic.eval (AssemblyConcrete.runtimeAlloc semantic p q).eval before expected (.cell semantic.eval.data.next) := finite.2.1
  have crossed : (before.regs .sp).toNat<(expected.regs .sp).toNat := by
    rw [fullPost.stack]
    have two : (2 : Word).toNat = 2 := by decide
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat,two]
    have upper := parent.room.upper
    omega
  obtain ⟨count,actual,after,events,countBound,firstTrace,firstCpu,firstBios⟩ := bios_execution_first_stop_exists
    (halt := fun current : State => (before.regs .sp).toNat<(current.regs .sp).toNat) raw crossed
  have lower : 512≤(before.regs .sp).toNat := by have bound := parent.room.lower; omega
  obtain ⟨auxiliary,countSame,stateSame,worldSame,eventsEmpty,cpu,bios⟩ :=
    apply_cons_observed_first_return parent.representation.runtime.evaluation first second kind
      parent.functionWord parent.argumentsWord capacity parent.bx parent.cs parent.ss lower parent.room.upper
      parent.code parent.entry firstTrace
  obtain ⟨post,rep,eventSound,worldSound,actualCpu,actualBios⟩ :=
    runtime_apply_cons_observed_goal readerContext printContext kind first second capacity
      before parent invariant count actual after events firstTrace
  rw [countSame,worldSound,eventSound] at firstTrace actualBios
  rw [countSame] at actualCpu
  exact ⟨actual,firstTrace,post,rep,actualCpu,actualBios⟩

/-- CONS satisfies the common Apply existence target with the allocated
semantic cell and preserved full lower RAM representation. -/
theorem runtime_apply_cons_first_return_goal (readerContext : AssemblyReader.ReaderContext)
    (printContext : AssemblyPrinter.PrintContext) {semantic : AssemblyConcrete.RuntimeEvalState} {limit reserve symbol : Nat}
    {arguments p tail q rest environment : Ptr}
    (kind : AssemblyLisp.builtinKind symbol=.cons)
    (first : AssemblyLisp.fetch semantic.eval arguments=some (p,tail))
    (second : AssemblyLisp.fetch semantic.eval tail=some (q,rest))
    (capacity : semantic.eval.data.next+1<8192) :
    RuntimeApplyFirstReturnGoal semantic (AssemblyConcrete.runtimeAlloc semantic p q) limit reserve (.atom symbol) arguments environment
      (.cell semantic.eval.data.next) [] := by
  intro before parent invariant
  obtain ⟨actual,firstTrace,post,rep,cpu,bios⟩ := runtime_apply_cons_first_return readerContext printContext parent invariant kind first second capacity
  exact ⟨23,actual,firstTrace,post,rep,cpu,bios⟩

/-- Complete allocating primitive base case pairs constructive first-return
existence with correctness of every actual first return under identical entry,
invariant and one-cell capacity. Both halves return the fresh semantic cell,
full heap/caller/name/cache/spare post and exact silent world/events. -/
theorem runtime_apply_cons_first_return_refines (readerContext : AssemblyReader.ReaderContext)
    (printContext : AssemblyPrinter.PrintContext) {semantic : AssemblyConcrete.RuntimeEvalState} {limit reserve symbol : Nat}
    {arguments p tail q rest environment : Ptr}
    (kind : AssemblyLisp.builtinKind symbol=.cons)
    (first : AssemblyLisp.fetch semantic.eval arguments=some (p,tail))
    (second : AssemblyLisp.fetch semantic.eval tail=some (q,rest))
    (capacity : semantic.eval.data.next+1<8192) :
    RuntimeApplyFirstReturnGoal semantic (AssemblyConcrete.runtimeAlloc semantic p q) limit reserve (.atom symbol) arguments environment (.cell semantic.eval.data.next) [] ∧
      RuntimeApplyObservedGoal semantic (AssemblyConcrete.runtimeAlloc semantic p q) limit reserve (.atom symbol) arguments environment (.cell semantic.eval.data.next) [] := by
  exact ⟨runtime_apply_cons_first_return_goal readerContext printContext kind first second capacity,
    runtime_apply_cons_observed_goal readerContext printContext kind first second capacity⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.runtime_apply_cons_first_return
#print axioms SectorLisp.X86.runtime_apply_cons_first_return_goal
#print axioms SectorLisp.X86.runtime_apply_cons_first_return_refines
