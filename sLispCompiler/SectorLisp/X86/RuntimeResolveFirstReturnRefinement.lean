import SectorLisp.X86.RuntimeResolvePrefixBios
import SectorLisp.X86.RuntimeApplyResolveObserved
import SectorLisp.X86.RuntimeCarFirstReturnRefinement

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- The finite actual resolver prefix and uniform constructive child Apply
IH produce a complete BIOS execution. Its genuine original-SP first stop is
then proved by the uniform observed child IH. Lookup is silent; the original
caller, full spare representation and exact output world/events are retained.
Neither child endpoint/count nor a successful resolver trace is a premise. -/
theorem runtime_apply_resolve_first_return_of_callee {input output : AssemblyConcrete.RuntimeEvalState}
    {before : State} {limit childReserve symbol : Nat} {function arguments environment result : Ptr}
    {events : List BiosEvent}
    (parent : RuntimeApplyEntry input before limit (max 16 childReserve) (.atom symbol) arguments environment)
    (invariant : RuntimeRecursiveInvariant input)
    (kind : AssemblyLisp.builtinKind symbol=.resolve)
    (lookup : AssemblyLisp.Assoc input.eval.data.heap (.atom symbol) environment function)
    (calleeExists : RuntimeApplyFirstReturnGoal input output limit childReserve function arguments environment result events)
    (calleeObserved : RuntimeApplyObservedGoal input output limit childReserve function arguments environment result events) :
    ∃ (count : Nat) (actual : State),
      BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        count before actual input.eval.world output.eval.world events ∧
      ApplyProcedurePost input.eval output.eval before actual result ∧ RuntimeSpareRep output actual limit ∧
      ArchitectureCore.Steps count before actual ∧
      BiosExecution count before actual input.eval.world output.eval.world events := by
  obtain ⟨misses,child,counted,prefixBios,setup,childEntry⟩ := runtime_apply_resolve_prefix_bios parent kind lookup
  obtain ⟨childCount,expected,childFirst,childPost,childRep,childCpu,childBios⟩ :=
    calleeExists child childEntry invariant
  have fullBios : BiosExecution ((4*misses+15)+childCount) before expected input.eval.world output.eval.world events := by
    simpa only [List.nil_append] using bios_execution_append prefixBios childBios
  have fullPost := resolved_entry_apply_post setup childPost parent.room.upper
  have crossed : (before.regs .sp).toNat<(expected.regs .sp).toNat := by
    rw [fullPost.stack]
    have two : (2 : Word).toNat=2 := by decide
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat,two]
    have upper := parent.room.upper
    omega
  obtain ⟨count,actual,after,actualEvents,countBound,firstTrace,firstCpu,firstBios⟩ :=
    bios_execution_first_stop_exists
      (halt := fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      fullBios crossed
  obtain ⟨post,rep,eventSound,worldSound,cpu,bios⟩ :=
    runtime_apply_resolve_observed_goal_of_callee kind lookup calleeObserved
      before parent invariant count actual after actualEvents firstTrace
  rw [worldSound,eventSound] at firstTrace bios
  exact ⟨count,actual,firstTrace,post,rep,cpu,bios⟩

/-- Named-function resolution lifts the two uniform recursive Apply IHs
into the common parent constructive goal under the same resource contract. -/
theorem runtime_apply_resolve_first_return_goal_of_callee {input output : AssemblyConcrete.RuntimeEvalState}
    {limit childReserve symbol : Nat} {function arguments environment result : Ptr} {events : List BiosEvent}
    (kind : AssemblyLisp.builtinKind symbol=.resolve)
    (lookup : AssemblyLisp.Assoc input.eval.data.heap (.atom symbol) environment function)
    (calleeExists : RuntimeApplyFirstReturnGoal input output limit childReserve function arguments environment result events)
    (calleeObserved : RuntimeApplyObservedGoal input output limit childReserve function arguments environment result events) :
    RuntimeApplyFirstReturnGoal input output limit (max 16 childReserve)
      (.atom symbol) arguments environment result events := by
  intro before parent invariant
  exact runtime_apply_resolve_first_return_of_callee parent invariant kind lookup calleeExists calleeObserved

/-- The resolve semantic constructor now has paired operational first-return
existence and universal actual-return correctness. Both child IHs still belong
to the full mutual semantic recursor; this branch does not itself establish
general evaluator/GC/binary refinement. -/
theorem runtime_apply_resolve_first_return_refines_of_callee {input output : AssemblyConcrete.RuntimeEvalState}
    {limit childReserve symbol : Nat} {function arguments environment result : Ptr} {events : List BiosEvent}
    (kind : AssemblyLisp.builtinKind symbol=.resolve)
    (lookup : AssemblyLisp.Assoc input.eval.data.heap (.atom symbol) environment function)
    (callee : RuntimeApplyFirstReturnGoal input output limit childReserve function arguments environment result events ∧
      RuntimeApplyObservedGoal input output limit childReserve function arguments environment result events) :
    RuntimeApplyFirstReturnGoal input output limit (max 16 childReserve) (.atom symbol) arguments environment result events ∧
      RuntimeApplyObservedGoal input output limit (max 16 childReserve) (.atom symbol) arguments environment result events :=
  ⟨runtime_apply_resolve_first_return_goal_of_callee kind lookup callee.1 callee.2,
    runtime_apply_resolve_observed_goal_of_callee kind lookup callee.2⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.runtime_apply_resolve_first_return_of_callee
#print axioms SectorLisp.X86.runtime_apply_resolve_first_return_goal_of_callee
#print axioms SectorLisp.X86.runtime_apply_resolve_first_return_refines_of_callee
