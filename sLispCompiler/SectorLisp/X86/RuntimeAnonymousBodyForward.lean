import SectorLisp.X86.RuntimeAnonymousBodyEntryBios
import SectorLisp.X86.RuntimeNilFirstReturnRefinement

namespace SectorLisp.X86

open AssemblyConcrete

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- A uniform constructive body Eval IH at the common input contract
completes actual anonymous Apply execution. The child entry and invariant
come from the real finite Pairlis prefix. The original caller and exact
output names/spare/world/events follow from the real body-entry tail frame.
This is complete forward execution, not universal first-stop correctness. -/
theorem runtime_apply_anonymous_bios_of_uniform_body {input output : AssemblyConcrete.RuntimeEvalState} {before : State}
    {limit bodyReserve address : Nat} {events : List BiosEvent} {result : Ptr}
    {tag functionTail parameters savedBodyTail arguments environment extended ignored bodyTail body rest : Ptr}
    {data : Lisp.State}
    (parent : RuntimeApplyEntry input before limit (max 16 bodyReserve) (.cell address) arguments environment)
    (invariant : RuntimeRecursiveInvariant input)
    (functionCell : AssemblyLisp.fetch input.eval (.cell address)=some (tag,functionTail))
    (tailCell : AssemblyLisp.fetch input.eval functionTail=some (parameters,savedBodyTail))
    (bindings : AssemblyLisp.Pairlis input.eval.data parameters arguments environment data extended)
    (currentTail : AssemblyLisp.fetch (runtimePairlis input data).eval functionTail=some (ignored,bodyTail))
    (currentBody : AssemblyLisp.fetch (runtimePairlis input data).eval bodyTail=some (body,rest))
    (capacity : data.next<8192)
    (bodyExists : RuntimeEvalFirstReturnGoal (runtimePairlis input data) output limit bodyReserve body extended result events) :
    ∃ rounds bodySteps expected,
      BiosExecution ((6+(AssemblyLisp.pairlisInstructionCount rounds+3))+bodySteps) before expected
        input.eval.world output.eval.world events ∧
      ApplyProcedurePost input.eval output.eval before expected result ∧ RuntimeSpareRep output expected limit ∧
      ArchitectureCore.Steps ((6+(AssemblyLisp.pairlisInstructionCount rounds+3))+bodySteps) before expected := by
  obtain ⟨rounds,child,prefixBios,setup,entry,middleInvariant⟩ := runtime_apply_anonymous_body_entry_bios
    parent invariant functionCell tailCell bindings currentTail currentBody capacity
  obtain ⟨bodySteps,expected,bodyFirst,bodyPost,spare,bodyCpu,bodyBios⟩ := bodyExists child entry middleInvariant
  have execution : BiosExecution ((6+(AssemblyLisp.pairlisInstructionCount rounds+3))+bodySteps) before expected
      input.eval.world output.eval.world events := by
    simpa only [List.nil_append] using bios_execution_append prefixBios bodyBios
  exact ⟨rounds,bodySteps,expected,execution,
    apply_tail_post_compose (apply_body_entry_tail_frame setup bindings) bodyPost parent.room.upper,
    spare,bios_execution_steps execution⟩

/-- The actual complete forward execution crosses the original caller SP,
so operational first-stop existence follows. The first-stop world/events
remain existential: proving its full semantic post and identifying those
effects requires the separate observed anonymous branch, still open.
No correctness claim is transferred from a later endpoint to an earlier stop. -/
theorem runtime_apply_anonymous_first_stop_exists_of_uniform_body {input output : AssemblyConcrete.RuntimeEvalState} {before : State}
    {limit bodyReserve address : Nat} {events : List BiosEvent} {result : Ptr}
    {tag functionTail parameters savedBodyTail arguments environment extended ignored bodyTail body rest : Ptr}
    {data : Lisp.State}
    (parent : RuntimeApplyEntry input before limit (max 16 bodyReserve) (.cell address) arguments environment)
    (invariant : RuntimeRecursiveInvariant input)
    (functionCell : AssemblyLisp.fetch input.eval (.cell address)=some (tag,functionTail))
    (tailCell : AssemblyLisp.fetch input.eval functionTail=some (parameters,savedBodyTail))
    (bindings : AssemblyLisp.Pairlis input.eval.data parameters arguments environment data extended)
    (currentTail : AssemblyLisp.fetch (runtimePairlis input data).eval functionTail=some (ignored,bodyTail))
    (currentBody : AssemblyLisp.fetch (runtimePairlis input data).eval bodyTail=some (body,rest))
    (capacity : data.next<8192)
    (bodyExists : RuntimeEvalFirstReturnGoal (runtimePairlis input data) output limit bodyReserve body extended result events) :
    ∃ count actual after actualEvents,
      BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        count before actual input.eval.world after actualEvents ∧
      ArchitectureCore.Steps count before actual ∧
      BiosExecution count before actual input.eval.world after actualEvents := by
  obtain ⟨rounds,bodySteps,expected,execution,post,spare,cpu⟩ := runtime_apply_anonymous_bios_of_uniform_body
    parent invariant functionCell tailCell bindings currentTail currentBody capacity bodyExists
  have crossed : (before.regs .sp).toNat<(expected.regs .sp).toNat := by
    rw [post.stack]
    have two : (2 : Word).toNat=2 := by decide
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat,two]
    have upper := parent.room.upper
    omega
  obtain ⟨count,actual,after,actualEvents,countBound,first,firstCpu,firstBios⟩ :=
    bios_execution_first_stop_exists
      (halt := fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      execution crossed
  exact ⟨count,actual,after,actualEvents,first,firstCpu,firstBios⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.runtime_apply_anonymous_bios_of_uniform_body
#print axioms SectorLisp.X86.runtime_apply_anonymous_first_stop_exists_of_uniform_body
