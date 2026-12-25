import SectorLisp.X86.RuntimeResolveObservedEntry
import SectorLisp.X86.RuntimeObservedGoals

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- The named-function constructor lifts a uniform resolved Apply observed
IH into the common parent goal. The actual original trace derives its own
finite Assoc first return, POP SI and resolved uniform entry at unchanged SP.
Lookup is silent and keeps the semantic state/invariant. The child full post
is transported through the real saved caller frame; exact original events,
world, names/spare and both execution models are retained. The uniform child
IH remains a duty for the full mutual semantic recursor. -/
theorem runtime_apply_resolve_observed_goal_of_callee {input output : AssemblyConcrete.RuntimeEvalState}
    {limit childReserve symbol : Nat} {function arguments environment result : Ptr} {events : List BiosEvent}
    (kind : AssemblyLisp.builtinKind symbol=.resolve)
    (lookup : AssemblyLisp.Assoc input.eval.data.heap (.atom symbol) environment function)
    (callee : RuntimeApplyObservedGoal input output limit childReserve function arguments environment result events) :
    RuntimeApplyObservedGoal input output limit (max 16 childReserve)
      (.atom symbol) arguments environment result events := by
  intro before parent invariant count actual after actualEvents observed
  obtain ⟨misses,remaining,child,counted,cost,tail,setup,entry⟩ :=
    runtime_apply_resolve_observed_entry parent kind lookup observed
  have firstChild : BiosExecutionUntil
      (fun machine => (child.regs .sp).toNat<(machine.regs .sp).toNat)
      remaining child actual input.eval.world after actualEvents := by
    simpa only [setup.tail.stack] using tail
  obtain ⟨post,rep,eventSound,worldSound,cpu,bios⟩ :=
    callee child entry invariant remaining actual after actualEvents firstChild
  exact ⟨resolved_entry_apply_post setup post parent.room.upper,rep,eventSound,worldSound,
    bios_until_steps observed,bios_until_raw observed⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.runtime_apply_resolve_observed_goal_of_callee
