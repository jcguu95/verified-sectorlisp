import SectorLisp.X86.ApplyEqObservedFirstReturn
import SectorLisp.X86.RuntimeCarFirstReturnRefinement

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- A finite pinned decoded EQ21 runtime constructs the actual first return
without assuming observed termination. Independent logical AF choices remain
in the universal half; false choices supply only this existence witness.
All noncanonical EQ interval tags and both operand identity cases are covered. -/
theorem runtime_apply_eq_first_return {semantic : AssemblyConcrete.RuntimeEvalState} {limit reserve symbol : Nat}
    {arguments p tail q rest environment : Ptr} {before : State}
    (parent : RuntimeApplyEntry semantic before limit reserve (.atom symbol) arguments environment)
    (invariant : RuntimeRecursiveInvariant semantic)
    (kind : AssemblyLisp.builtinKind symbol=.eq)
    (first : AssemblyLisp.fetch semantic.eval arguments=some (p,tail))
    (second : AssemblyLisp.fetch semantic.eval tail=some (q,rest)) :
    ∃ actual : State,
      BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        21 before actual semantic.eval.world semantic.eval.world [] ∧
      ApplyProcedurePost semantic.eval semantic.eval before actual (AssemblyLisp.eqResult p q) ∧
      RuntimeSpareRep semantic actual limit ∧ ArchitectureCore.Steps 21 before actual ∧
      BiosExecution 21 before actual semantic.eval.world semantic.eval.world [] := by
  have finite := observed_apply_eq_runtime parent.functionWord kind parent.code parent.entry false false false
  have fullBios := bios_execution_base_steps finite semantic.eval.world
  have fullPost := (apply_eq_execution parent.representation.runtime.evaluation first second kind
    parent.functionWord parent.argumentsWord parent.bx parent.code parent.entry parent.room.upper false false false).2
  have crossed : (before.regs .sp).toNat<((applyEqRun false false false before).regs .sp).toNat := by
    rw [fullPost.stack]
    have two : (2 : Word).toNat = 2 := by decide
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat,two]
    have upper := parent.room.upper
    omega
  obtain ⟨count,actual,after,events,countBound,firstTrace,firstCpu,firstBios⟩ :=
    bios_execution_first_stop_exists
      (halt := fun current : State => (before.regs .sp).toNat<(current.regs .sp).toNat) fullBios crossed
  obtain ⟨dispatchAuxiliary,firstAuxiliary,lastAuxiliary,countSame,stateSame,worldSame,eventsEmpty,cpu,bios⟩ :=
    apply_eq_observed_first_return parent.functionWord kind parent.code parent.entry parent.room.upper firstTrace
  obtain ⟨post,rep,eventSound,worldSound,actualCpu,actualBios⟩ :=
    runtime_apply_eq_observed_goal kind first second before parent invariant count actual after events firstTrace
  rw [countSame,worldSound,eventSound] at firstTrace actualBios
  rw [countSame] at actualCpu
  exact ⟨actual,firstTrace,post,rep,actualCpu,actualBios⟩

/-- EQ supplies the common Apply existence target from the same original
entry/invariant and two semantic argument cells, with exact world/events. -/
theorem runtime_apply_eq_first_return_goal {semantic : AssemblyConcrete.RuntimeEvalState} {limit reserve symbol : Nat}
    {arguments p tail q rest environment : Ptr}
    (kind : AssemblyLisp.builtinKind symbol=.eq)
    (first : AssemblyLisp.fetch semantic.eval arguments=some (p,tail))
    (second : AssemblyLisp.fetch semantic.eval tail=some (q,rest)) :
    RuntimeApplyFirstReturnGoal semantic semantic limit reserve (.atom symbol) arguments environment (AssemblyLisp.eqResult p q) [] := by
  intro before parent invariant
  obtain ⟨actual,firstTrace,post,rep,cpu,bios⟩ := runtime_apply_eq_first_return parent invariant kind first second
  exact ⟨21,actual,firstTrace,post,rep,cpu,bios⟩

/-- Complete EQ base case pairs constructive first-return existence with
full correctness of every admitted actual first return under identical initial
entry, invariant and resource conditions. Three logical AF choices remain free
in the universal execution, and the result is encoded pointer identity. -/
theorem runtime_apply_eq_first_return_refines {semantic : AssemblyConcrete.RuntimeEvalState} {limit reserve symbol : Nat}
    {arguments p tail q rest environment : Ptr}
    (kind : AssemblyLisp.builtinKind symbol=.eq)
    (first : AssemblyLisp.fetch semantic.eval arguments=some (p,tail))
    (second : AssemblyLisp.fetch semantic.eval tail=some (q,rest)) :
    RuntimeApplyFirstReturnGoal semantic semantic limit reserve (.atom symbol) arguments environment (AssemblyLisp.eqResult p q) [] ∧
      RuntimeApplyObservedGoal semantic semantic limit reserve (.atom symbol) arguments environment (AssemblyLisp.eqResult p q) [] := by
  exact ⟨runtime_apply_eq_first_return_goal kind first second,runtime_apply_eq_observed_goal kind first second⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.runtime_apply_eq_first_return
#print axioms SectorLisp.X86.runtime_apply_eq_first_return_goal
#print axioms SectorLisp.X86.runtime_apply_eq_first_return_refines
