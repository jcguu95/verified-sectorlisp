import SectorLisp.X86.CdrBuiltinRuntime
import SectorLisp.X86.ApplyCdrObservedFirstReturn
import SectorLisp.X86.RuntimeCarFirstReturnRefinement

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- Pinned decoded Apply17 constructs a finite execution without assuming
any observed return. First-stop extraction then establishes its exact count,
full semantic/caller/heap/name/cache/spare contract and exact world/events.
Every symbol in the CDR kind interval is supported, including noncanonical tags. -/
theorem runtime_apply_cdr_first_return {semantic : AssemblyConcrete.RuntimeEvalState} {limit reserve symbol : Nat}
    {arguments first rest value other environment : Ptr} {before : State}
    (parent : RuntimeApplyEntry semantic before limit reserve (.atom symbol) arguments environment)
    (invariant : RuntimeRecursiveInvariant semantic)
    (kind : AssemblyLisp.builtinKind symbol=.cdr)
    (cell : AssemblyLisp.fetch semantic.eval arguments=some (first,rest))
    (firstCell : AssemblyLisp.fetch semantic.eval first=some (value,other)) :
    ∃ actual : State,
      BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        17 before actual semantic.eval.world semantic.eval.world [] ∧
      ApplyProcedurePost semantic.eval semantic.eval before actual other ∧ RuntimeSpareRep semantic actual limit ∧
      ArchitectureCore.Steps 17 before actual ∧
      BiosExecution 17 before actual semantic.eval.world semantic.eval.world [] := by
  have finite := observed_apply_cdr_runtime parent.functionWord kind parent.code parent.entry false
  have fullBios := bios_execution_base_steps finite semantic.eval.world
  have fullPost := (apply_cdr_execution parent.representation.runtime.evaluation cell firstCell
    parent.functionWord parent.argumentsWord kind parent.direction parent.code parent.entry parent.room.upper false).2
  have crossed : (before.regs .sp).toNat<((applyCdrRun false before).regs .sp).toNat := by
    rw [fullPost.stack]
    have two : (2 : Word).toNat = 2 := by decide
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat,two]
    have upper := parent.room.upper
    omega
  obtain ⟨count,actual,after,events,countBound,firstTrace,firstCpu,firstBios⟩ :=
    bios_execution_first_stop_exists
      (halt := fun current : State => (before.regs .sp).toNat<(current.regs .sp).toNat) fullBios crossed
  obtain ⟨auxiliary,countSame,stateSame,worldSame,eventsEmpty,cpu,bios⟩ :=
    apply_cdr_observed_first_return parent.functionWord kind parent.code parent.entry parent.room.upper firstTrace
  obtain ⟨post,rep,eventSound,worldSound,actualCpu,actualBios⟩ :=
    runtime_apply_cdr_observed_goal kind cell firstCell before parent invariant count actual after events firstTrace
  rw [countSame,worldSound,eventSound] at firstTrace actualBios
  rw [countSame] at actualCpu
  exact ⟨actual,firstTrace,post,rep,actualCpu,actualBios⟩

/-- CDR produces the common Apply first-return existence target from its
initial representation and argument cells, without a child return oracle. -/
theorem runtime_apply_cdr_first_return_goal {semantic : AssemblyConcrete.RuntimeEvalState} {limit reserve symbol : Nat}
    {arguments first rest value other environment : Ptr}
    (kind : AssemblyLisp.builtinKind symbol=.cdr)
    (cell : AssemblyLisp.fetch semantic.eval arguments=some (first,rest))
    (firstCell : AssemblyLisp.fetch semantic.eval first=some (value,other)) :
    RuntimeApplyFirstReturnGoal semantic semantic limit reserve (.atom symbol) arguments environment other [] := by
  intro before parent invariant
  obtain ⟨actual,first,post,rep,cpu,bios⟩ := runtime_apply_cdr_first_return parent invariant kind cell firstCell
  exact ⟨17,actual,first,post,rep,cpu,bios⟩

/-- Complete CDR base case: constructive actual first-return existence and
full correctness of every admitted actual first return under the same common
initial entry, invariant and resource conditions. -/
theorem runtime_apply_cdr_first_return_refines {semantic : AssemblyConcrete.RuntimeEvalState} {limit reserve symbol : Nat}
    {arguments first rest value other environment : Ptr}
    (kind : AssemblyLisp.builtinKind symbol=.cdr)
    (cell : AssemblyLisp.fetch semantic.eval arguments=some (first,rest))
    (firstCell : AssemblyLisp.fetch semantic.eval first=some (value,other)) :
    RuntimeApplyFirstReturnGoal semantic semantic limit reserve (.atom symbol) arguments environment other [] ∧
      RuntimeApplyObservedGoal semantic semantic limit reserve (.atom symbol) arguments environment other [] := by
  exact ⟨runtime_apply_cdr_first_return_goal kind cell firstCell,
    runtime_apply_cdr_observed_goal kind cell firstCell⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.runtime_apply_cdr_first_return
#print axioms SectorLisp.X86.runtime_apply_cdr_first_return_goal
#print axioms SectorLisp.X86.runtime_apply_cdr_first_return_refines
