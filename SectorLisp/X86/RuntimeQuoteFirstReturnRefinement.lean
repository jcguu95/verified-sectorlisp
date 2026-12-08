import SectorLisp.X86.EvalQuoteObservedFirstReturn
import SectorLisp.X86.RuntimeNilFirstReturnRefinement

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- Finite decoded QUOTE supplies an actual first return independently of
observed-return success. Both original semantic fetches determine its value.
The unrestricted first-stop witness is then proved to contain ten steps and
to satisfy the complete representation, original caller and world contract. -/
theorem runtime_eval_quote_first_return {semantic : AssemblyConcrete.RuntimeEvalState} {limit reserve address : Nat}
    {arguments value rest environment : Ptr} {before : State}
    (parent : RuntimeEvalEntry semantic before limit reserve (.cell address) environment)
    (invariant : RuntimeRecursiveInvariant semantic)
    (cell : AssemblyLisp.fetch semantic.eval (.cell address)=some (.atom 12,arguments))
    (argumentCell : AssemblyLisp.fetch semantic.eval arguments=some (value,rest)) :
    ∃ actual : State,
      BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        10 before actual semantic.eval.world semantic.eval.world [] ∧
      EvalProcedurePost semantic.eval semantic.eval before actual value ∧ RuntimeSpareRep semantic actual limit ∧
      ArchitectureCore.Steps 10 before actual ∧
      BiosExecution 10 before actual semantic.eval.world semantic.eval.world [] := by
  have raw := bios_execution_base_steps (eval_quote_runtime_execution parent.representation.runtime.evaluation
    cell parent.expressionWord parent.direction parent.code parent.entry false) semantic.eval.world
  have full := eval_quote_execution parent.representation.runtime.evaluation cell argumentCell
    parent.expressionWord parent.direction parent.code parent.entry false
  have crossed : (before.regs .sp).toNat<((evalQuoteRun false before).regs .sp).toNat := by
    rw [full.2.1.stack]
    change (before.regs .sp).toNat < ((before.regs .sp).toNat+2)%65536
    have upper := parent.room.upper
    omega
  obtain ⟨count,actual,next,events,countBound,first,firstCpu,firstBios⟩ :=
    bios_execution_first_stop_exists
      (halt := fun current : State => (before.regs .sp).toNat<(current.regs .sp).toNat) raw crossed
  obtain ⟨auxiliary,countSame,stateSame,worldSame,eventsEmpty,cpu,bios⟩ :=
    eval_quote_observed_first_return parent.representation.runtime.evaluation cell argumentCell
      parent.expressionWord parent.direction parent.code parent.entry parent.room.upper first
  obtain ⟨post,rep,eventSound,worldSound,actualCpu,actualBios⟩ :=
    runtime_eval_quote_observed_goal cell argumentCell before parent invariant count actual next events first
  rw [countSame,worldSound,eventSound] at first actualBios
  rw [countSame] at actualCpu
  exact ⟨actual,first,post,rep,actualCpu,actualBios⟩

/-- QUOTE supplies the same existence target as NIL from each uniform entry. -/
theorem runtime_eval_quote_first_return_goal {semantic : AssemblyConcrete.RuntimeEvalState} {limit reserve address : Nat}
    {arguments value rest environment : Ptr}
    (cell : AssemblyLisp.fetch semantic.eval (.cell address)=some (.atom 12,arguments))
    (argumentCell : AssemblyLisp.fetch semantic.eval arguments=some (value,rest)) :
    RuntimeEvalFirstReturnGoal semantic semantic limit reserve (.cell address) environment value [] := by
  intro before parent invariant
  obtain ⟨actual,first,post,rep,cpu,bios⟩ := runtime_eval_quote_first_return parent invariant cell argumentCell
  exact ⟨10,actual,first,post,rep,cpu,bios⟩

/-- Complete QUOTE base case: real first-return existence and correctness
of every admitted actual first return. All caller/heap/name/cache/spare and
exact event/world conditions are conclusions. No recursive machine IH. -/
theorem runtime_eval_quote_first_return_refines {semantic : AssemblyConcrete.RuntimeEvalState} {limit reserve address : Nat}
    {arguments value rest environment : Ptr}
    (cell : AssemblyLisp.fetch semantic.eval (.cell address)=some (.atom 12,arguments))
    (argumentCell : AssemblyLisp.fetch semantic.eval arguments=some (value,rest)) :
    RuntimeEvalFirstReturnGoal semantic semantic limit reserve (.cell address) environment value [] ∧
      RuntimeEvalObservedGoal semantic semantic limit reserve (.cell address) environment value [] := by
  exact ⟨runtime_eval_quote_first_return_goal cell argumentCell,runtime_eval_quote_observed_goal cell argumentCell⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.runtime_eval_quote_first_return
#print axioms SectorLisp.X86.runtime_eval_quote_first_return_goal
#print axioms SectorLisp.X86.runtime_eval_quote_first_return_refines
