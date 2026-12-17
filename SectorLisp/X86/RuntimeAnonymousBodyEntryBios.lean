import SectorLisp.X86.ApplyAnonymousRuntimeSpareBios
import SectorLisp.X86.RuntimeRecursiveInvariant

namespace SectorLisp.X86

open AssemblyConcrete

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- Actual anonymous setup, finite Pairlis and current-heap body reads
construct the full common body Eval entry. Its invariant is derived from the
initial valid heap and finite binding semantics; no body result, desired
post-Pairlis representation or successful child machine is assumed. The real
saved function-tail slot is consumed, restoring the original caller SP.
Names and spare RAM are retained across the two allocations per binding. -/
theorem runtime_apply_anonymous_body_entry_bios {input : AssemblyConcrete.RuntimeEvalState} {before : State}
    {limit bodyReserve address : Nat}
    {tag functionTail parameters savedBodyTail arguments environment extended ignored bodyTail body rest : Ptr}
    {data : Lisp.State}
    (parent : RuntimeApplyEntry input before limit (max 16 bodyReserve) (.cell address) arguments environment)
    (invariant : RuntimeRecursiveInvariant input)
    (functionCell : AssemblyLisp.fetch input.eval (.cell address)=some (tag,functionTail))
    (tailCell : AssemblyLisp.fetch input.eval functionTail=some (parameters,savedBodyTail))
    (bindings : AssemblyLisp.Pairlis input.eval.data parameters arguments environment data extended)
    (currentTail : AssemblyLisp.fetch (runtimePairlis input data).eval functionTail=some (ignored,bodyTail))
    (currentBody : AssemblyLisp.fetch (runtimePairlis input data).eval bodyTail=some (body,rest))
    (capacity : data.next<8192) :
    ∃ rounds child,
      BiosExecution (6+(AssemblyLisp.pairlisInstructionCount rounds+3)) before child
        input.eval.world (runtimePairlis input data).eval.world [] ∧
      ApplyBodyEntryPost input.eval before child data functionTail parameters extended bodyTail body
        (runtimeNames input) input.finish ∧
      RuntimeEvalEntry (runtimePairlis input data) child limit bodyReserve body extended ∧
      RuntimeRecursiveInvariant (runtimePairlis input data) := by
  have minimum : 16≤max 16 bodyReserve := Nat.le_max_left _ _
  have covered : 6≤max 16 bodyReserve := by omega
  have floor := runtime_stack_room_prefix_floor parent.room (used := 6) covered
  have parametersBound := (assembly_fetch_words parent.representation.runtime.evaluation tailCell).1.1
  have middleInvariant := (runtime_pairlis_recursive_invariant parent invariant parametersBound bindings).1
  obtain ⟨rounds,child,execution,post,spare⟩ := apply_anonymous_body_runtime_spare_bios parent.representation
    functionCell tailCell bindings currentTail currentBody parent.functionWord parent.argumentsWord
    parent.environmentWord parent.environmentBound parent.direction parent.code parent.entry capacity parent.bx
    parent.cs parent.ss floor.1 parent.room.upper floor.2.2 floor.2.1
  obtain ⟨rep,code,ip,expression,bodyBound,environmentWord,environmentBound,stack,bx,
      segments,direction,interrupt,trap,table,caller⟩ := apply_body_entry_contract post
  have stackWord : child.regs .sp=before.regs .sp-BitVec.ofNat 16 0 := by simpa using stack
  have room := runtime_stack_room_child (output := runtimePairlis input data) (offset := 0)
    (childReserve := bodyReserve) parent.room (by simpa using Nat.le_max_right 16 bodyReserve) stackWord rfl
  have common : RuntimeCallPre (runtimePairlis input data) child limit bodyReserve extended :=
    ⟨spare,code,(congrFun segments .cs).trans parent.cs,(congrFun segments .ss).trans parent.ss,
      (congrFun segments .es).trans parent.es,bx.trans parent.bx,direction.trans parent.direction,room,
      environmentWord,environmentBound⟩
  exact ⟨rounds,child,execution,post,⟨common,ip,expression,bodyBound⟩,middleInvariant⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.runtime_apply_anonymous_body_entry_bios
