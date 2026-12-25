import SectorLisp.X86.EvlisNilObservedFirstReturn
import SectorLisp.X86.BiosExecutionFirstStop

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- The existence half of Evlis refinement uses exactly the same initial
entry and semantic invariant as the universal observed-return half. An actual
first operational return, full representation, exact events/world and both
execution models must be produced, not assumed as input. -/
def RuntimeEvlisFirstReturnGoal (input output : AssemblyConcrete.RuntimeEvalState) (limit reserve : Nat)
    (expression environment result : Ptr) (events : List BiosEvent) : Prop :=
  ∀ before : State, RuntimeEvlisEntry input before limit reserve expression environment →
    RuntimeRecursiveInvariant input →
    ∃ (count : Nat) (actual : State),
      BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        count before actual input.eval.world output.eval.world events ∧
      EvlisProcedurePost input.eval output.eval before actual result ∧ RuntimeSpareRep output actual limit ∧
      ArchitectureCore.Steps count before actual ∧
      BiosExecution count before actual input.eval.world output.eval.world events

/-- A finite decoded NIL execution supplies a first return independently of
any observed-return oracle. Arbitrary TEST AF is allowed by the model; false
is selected only to construct the existence witness. The backward theorem
then proves its actual first-return count is four and supplies the full post. -/
theorem runtime_evlis_nil_first_return {semantic : AssemblyConcrete.RuntimeEvalState} {limit reserve : Nat}
    {environment : Ptr} {before : State}
    (parent : RuntimeEvlisEntry semantic before limit reserve (.atom 0) environment)
    (invariant : RuntimeRecursiveInvariant semantic) :
    ∃ actual : State,
      BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        4 before actual semantic.eval.world semantic.eval.world [] ∧
      EvlisProcedurePost semantic.eval semantic.eval before actual (.atom 0) ∧
      RuntimeSpareRep semantic actual limit ∧ ArchitectureCore.Steps 4 before actual ∧
      BiosExecution 4 before actual semantic.eval.world semantic.eval.world [] := by
  have nil : before.regs .di=0 := parent.argumentsWord.trans (by decide)
  have raw := bios_execution_base_steps (evlis_nil_runtime_execution parent.code parent.entry nil false)
    semantic.eval.world
  have fullPost := evlis_nil_procedure_post parent.representation.runtime.evaluation parent.code nil false
  have crossed : (before.regs .sp).toNat<((evlisNil2 false before).regs .sp).toNat := by
    rw [fullPost.stack]
    change (before.regs .sp).toNat < ((before.regs .sp).toNat+2)%65536
    have upper := parent.room.upper
    omega
  obtain ⟨count,actual,next,events,countBound,first,firstCpu,firstBios⟩ :=
    bios_execution_first_stop_exists
      (halt := fun current : State => (before.regs .sp).toNat<(current.regs .sp).toNat) raw crossed
  obtain ⟨auxiliary,countSame,stateSame,worldSame,eventsEmpty,cpu,bios⟩ :=
    evlis_nil_observed_first_return parent.code parent.entry nil parent.room.upper first
  obtain ⟨post,rep,eventSound,worldSound,actualCpu,actualBios⟩ :=
    runtime_evlis_nil_observed_goal before parent invariant count actual next events first
  rw [countSame,worldSound,eventSound] at first actualBios
  rw [countSame] at actualCpu
  exact ⟨actual,first,post,rep,actualCpu,actualBios⟩

/-- NIL supplies the general existence target for every common initial entry. -/
theorem runtime_evlis_nil_first_return_goal {semantic : AssemblyConcrete.RuntimeEvalState} {limit reserve : Nat}
    {environment : Ptr} :
    RuntimeEvlisFirstReturnGoal semantic semantic limit reserve (.atom 0) environment (.atom 0) [] := by
  intro before parent invariant
  obtain ⟨actual,first,post,rep,cpu,bios⟩ := runtime_evlis_nil_first_return parent invariant
  exact ⟨4,actual,first,post,rep,cpu,bios⟩

/-- Both halves of the NIL base case: a real first return exists, and every
admitted actual first return satisfies the same complete Lisp contract.
Neither firmware success nor a recursive machine completion is a premise. -/
theorem runtime_evlis_nil_first_return_refines {semantic : AssemblyConcrete.RuntimeEvalState} {limit reserve : Nat}
    {environment : Ptr} :
    RuntimeEvlisFirstReturnGoal semantic semantic limit reserve (.atom 0) environment (.atom 0) [] ∧
      RuntimeEvlisObservedGoal semantic semantic limit reserve (.atom 0) environment (.atom 0) [] := by
  exact ⟨runtime_evlis_nil_first_return_goal,runtime_evlis_nil_observed_goal⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.RuntimeEvlisFirstReturnGoal
#print axioms SectorLisp.X86.runtime_evlis_nil_first_return
#print axioms SectorLisp.X86.runtime_evlis_nil_first_return_goal
#print axioms SectorLisp.X86.runtime_evlis_nil_first_return_refines
