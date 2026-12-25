import SectorLisp.X86.RuntimeAnonymousObservedBodyEntry
import SectorLisp.X86.RuntimeAnonymousBodyForward
import SectorLisp.X86.RuntimeCarFirstReturnRefinement

namespace SectorLisp.X86

open AssemblyConcrete

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- The actual anonymous prefix, finite Pairlis and current body reads derive
one uniform body Eval entry from the original arbitrary first-stop trace.
The real restored SP retargets that same tail to the body boundary. The body
observed IH supplies its full post, spare bytes and exact effects; the actual
entry frame composes the result back to the original Apply caller. -/
theorem runtime_apply_anonymous_observed_goal_of_body {input output : AssemblyConcrete.RuntimeEvalState}
    {limit bodyReserve address : Nat} {result : Ptr} {events : List BiosEvent}
    {tag functionTail parameters savedBodyTail arguments environment extended ignored bodyTail body rest : Ptr}
    {data : Lisp.State}
    (functionCell : AssemblyLisp.fetch input.eval (.cell address)=some (tag,functionTail))
    (tailCell : AssemblyLisp.fetch input.eval functionTail=some (parameters,savedBodyTail))
    (bindings : AssemblyLisp.Pairlis input.eval.data parameters arguments environment data extended)
    (currentTail : AssemblyLisp.fetch (runtimePairlis input data).eval functionTail=some (ignored,bodyTail))
    (currentBody : AssemblyLisp.fetch (runtimePairlis input data).eval bodyTail=some (body,rest))
    (capacity : data.next<8192)
    (bodyObserved : RuntimeEvalObservedGoal (runtimePairlis input data) output limit bodyReserve body extended result events) :
    RuntimeApplyObservedGoal input output limit (max 16 bodyReserve)
      (.cell address) arguments environment result events := by
  intro before parent invariant count actual next actualEvents original
  obtain ⟨rounds,remaining,child,counted,cost,tail,setup,entry,middleInvariant⟩ :=
    runtime_apply_anonymous_observed_body_entry parent invariant functionCell tailCell
      bindings currentTail currentBody capacity original
  have frame := apply_body_entry_tail_frame setup bindings
  have childObserved :
      BiosExecutionUntil (fun current => (child.regs .sp).toNat<(current.regs .sp).toNat)
        remaining child actual (runtimePairlis input data).eval.world next actualEvents := by
    simpa only [frame.stack,AssemblyConcrete.runtimePairlis] using tail
  obtain ⟨bodyPost,spare,eventSound,worldSound,childCpu,childBios⟩ :=
    bodyObserved child entry middleInvariant remaining actual next actualEvents childObserved
  have post := apply_tail_post_compose frame bodyPost parent.room.upper
  exact ⟨post,spare,eventSound,worldSound,bios_until_steps original,bios_until_raw original⟩

/-- Uniform constructive body Eval yields a finite complete anonymous Apply
execution and hence a genuine first stop. The separate uniform observed body
IH proves that extracted original first stop has the complete parent post and
exact output world/events. No child endpoint/count/completion oracle is used;
world/event rewrites apply only to BIOS relations, never architecture steps. -/
theorem runtime_apply_anonymous_first_return_of_body {input output : AssemblyConcrete.RuntimeEvalState}
    {limit bodyReserve address : Nat} {result : Ptr} {events : List BiosEvent}
    {tag functionTail parameters savedBodyTail arguments environment extended ignored bodyTail body rest : Ptr}
    {data : Lisp.State} {before : State}
    (parent : RuntimeApplyEntry input before limit (max 16 bodyReserve) (.cell address) arguments environment)
    (invariant : RuntimeRecursiveInvariant input)
    (functionCell : AssemblyLisp.fetch input.eval (.cell address)=some (tag,functionTail))
    (tailCell : AssemblyLisp.fetch input.eval functionTail=some (parameters,savedBodyTail))
    (bindings : AssemblyLisp.Pairlis input.eval.data parameters arguments environment data extended)
    (currentTail : AssemblyLisp.fetch (runtimePairlis input data).eval functionTail=some (ignored,bodyTail))
    (currentBody : AssemblyLisp.fetch (runtimePairlis input data).eval bodyTail=some (body,rest))
    (capacity : data.next<8192)
    (bodyExists : RuntimeEvalFirstReturnGoal (runtimePairlis input data) output limit bodyReserve body extended result events)
    (bodyObserved : RuntimeEvalObservedGoal (runtimePairlis input data) output limit bodyReserve body extended result events) :
    ∃ (count : Nat) (actual : State),
      BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        count before actual input.eval.world output.eval.world events ∧
      ApplyProcedurePost input.eval output.eval before actual result ∧ RuntimeSpareRep output actual limit ∧
      ArchitectureCore.Steps count before actual ∧
      BiosExecution count before actual input.eval.world output.eval.world events := by
  obtain ⟨count,actual,after,actualEvents,first,firstCpu,firstBios⟩ :=
    runtime_apply_anonymous_first_stop_exists_of_uniform_body parent invariant functionCell tailCell
      bindings currentTail currentBody capacity bodyExists
  obtain ⟨post,spare,eventSound,worldSound,cpu,bios⟩ :=
    runtime_apply_anonymous_observed_goal_of_body functionCell tailCell bindings currentTail currentBody
      capacity bodyObserved before parent invariant count actual after actualEvents first
  rw [worldSound,eventSound] at first bios
  exact ⟨count,actual,first,post,spare,cpu,bios⟩

/-- The two uniform body Eval IHs lift to Apply first-return existence under
the same initial entry, invariant and max16/bodyReserve resource contract as
the universal observed goal. Finite Pairlis capacity remains explicit. -/
theorem runtime_apply_anonymous_first_return_goal_of_body {input output : AssemblyConcrete.RuntimeEvalState}
    {limit bodyReserve address : Nat} {result : Ptr} {events : List BiosEvent}
    {tag functionTail parameters savedBodyTail arguments environment extended ignored bodyTail body rest : Ptr}
    {data : Lisp.State}
    (functionCell : AssemblyLisp.fetch input.eval (.cell address)=some (tag,functionTail))
    (tailCell : AssemblyLisp.fetch input.eval functionTail=some (parameters,savedBodyTail))
    (bindings : AssemblyLisp.Pairlis input.eval.data parameters arguments environment data extended)
    (currentTail : AssemblyLisp.fetch (runtimePairlis input data).eval functionTail=some (ignored,bodyTail))
    (currentBody : AssemblyLisp.fetch (runtimePairlis input data).eval bodyTail=some (body,rest))
    (capacity : data.next<8192)
    (bodyExists : RuntimeEvalFirstReturnGoal (runtimePairlis input data) output limit bodyReserve body extended result events)
    (bodyObserved : RuntimeEvalObservedGoal (runtimePairlis input data) output limit bodyReserve body extended result events) :
    RuntimeApplyFirstReturnGoal input output limit (max 16 bodyReserve)
      (.cell address) arguments environment result events := by
  intro before parent invariant
  exact runtime_apply_anonymous_first_return_of_body parent invariant functionCell tailCell
    bindings currentTail currentBody capacity bodyExists bodyObserved

/-- The anonymous constructor has paired constructive actual first-return
existence and universal observed-return correctness from the paired uniform
body Eval IH. Those recursive IHs still belong to the complete mutual proof;
this branch alone does not close evaluator/GC/fixed-binary refinement. -/
theorem runtime_apply_anonymous_first_return_refines_of_body {input output : AssemblyConcrete.RuntimeEvalState}
    {limit bodyReserve address : Nat} {result : Ptr} {events : List BiosEvent}
    {tag functionTail parameters savedBodyTail arguments environment extended ignored bodyTail body rest : Ptr}
    {data : Lisp.State}
    (functionCell : AssemblyLisp.fetch input.eval (.cell address)=some (tag,functionTail))
    (tailCell : AssemblyLisp.fetch input.eval functionTail=some (parameters,savedBodyTail))
    (bindings : AssemblyLisp.Pairlis input.eval.data parameters arguments environment data extended)
    (currentTail : AssemblyLisp.fetch (runtimePairlis input data).eval functionTail=some (ignored,bodyTail))
    (currentBody : AssemblyLisp.fetch (runtimePairlis input data).eval bodyTail=some (body,rest))
    (capacity : data.next<8192)
    (bodyIH : RuntimeEvalFirstReturnGoal (runtimePairlis input data) output limit bodyReserve body extended result events ∧
      RuntimeEvalObservedGoal (runtimePairlis input data) output limit bodyReserve body extended result events) :
    RuntimeApplyFirstReturnGoal input output limit (max 16 bodyReserve)
      (.cell address) arguments environment result events ∧
      RuntimeApplyObservedGoal input output limit (max 16 bodyReserve)
        (.cell address) arguments environment result events :=
  ⟨runtime_apply_anonymous_first_return_goal_of_body functionCell tailCell bindings currentTail currentBody
      capacity bodyIH.1 bodyIH.2,
    runtime_apply_anonymous_observed_goal_of_body functionCell tailCell bindings currentTail currentBody
      capacity bodyIH.2⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.runtime_apply_anonymous_observed_goal_of_body
#print axioms SectorLisp.X86.runtime_apply_anonymous_first_return_of_body
#print axioms SectorLisp.X86.runtime_apply_anonymous_first_return_goal_of_body
#print axioms SectorLisp.X86.runtime_apply_anonymous_first_return_refines_of_body
