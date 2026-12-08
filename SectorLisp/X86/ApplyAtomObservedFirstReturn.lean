import SectorLisp.X86.AtomBuiltinObserved
import SectorLisp.X86.ApplyAtom
import SectorLisp.X86.RuntimePureFrames
import SectorLisp.X86.RuntimeObservedGoals

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- Any actual ATOM Apply first return traverses TEST/JNS2, low builtin
header4 and one actual four-step ATOM tail. All three independent logical
auxiliary choices are extracted from the original observed execution.
Count10, endpoint and exact unchanged world/empty events are conclusions. -/
theorem apply_atom_observed_first_return {count : Nat} {before actual : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (word : before.regs .ax=50) (code : RuntimeCodeLoaded before) (entry : before.ip=334)
    (upper : (before.regs .sp).toNat+1<32768)
    (observed : BiosExecutionUntil
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before actual world after events) :
    ∃ dispatchAuxiliary testAuxiliary xorAuxiliary, count=10 ∧
      actual=applyAtomRun dispatchAuxiliary testAuxiliary xorAuxiliary before ∧ after=world ∧ events=[] ∧
      ArchitectureCore.Steps count before actual ∧ BiosExecution count before actual world after events := by
  have excluded : ∀ current : State, (current.regs .sp).toNat≤(before.regs .sp).toNat →
      ¬(before.regs .sp).toNat<(current.regs .sp).toNat := by
    intro current bounded
    omega
  obtain ⟨dispatchAuxiliary,tailCount,headerCost,tail,tailCode,dispatchFrame,headerFrame,headerIp⟩ :=
    apply_builtin_bounded_until_header (symbol := 50) word (by decide) code entry (Nat.le_refl _) excluded observed
  have tailSp : (builtinHeader4 (applyDispatch dispatchAuxiliary before)).regs .sp=before.regs .sp :=
    (headerFrame.registers .sp (by decide)).trans (congrFun dispatchFrame.registers .sp)
  have tailIp : (builtinHeader4 (applyDispatch dispatchAuxiliary before)).ip=367 := by simpa using headerIp
  have firstTail : BiosExecutionUntil
      (fun current => ((builtinHeader4 (applyDispatch dispatchAuxiliary before)).regs .sp).toNat<
        (current.regs .sp).toNat) tailCount (builtinHeader4 (applyDispatch dispatchAuxiliary before))
      actual world after events := by
    simpa only [tailSp] using tail
  obtain ⟨testAuxiliary,xorAuxiliary,tailCost,same,worldSame,eventsEmpty,tailCpu,tailBios⟩ :=
    atom_builtin_observed_first_return tailCode tailIp (by simpa only [tailSp] using upper) firstTail
  have stateSame : actual=applyAtomRun dispatchAuxiliary testAuxiliary xorAuxiliary before := same
  exact ⟨dispatchAuxiliary,testAuxiliary,xorAuxiliary,by omega,stateSame,worldSame,eventsEmpty,
    bios_until_steps observed,bios_until_raw observed⟩

/-- The actual first argument determines the semantic boolean. Every ATOM
first return has the complete original caller, heap/name/cache/spare contract,
with unchanged world and empty events under the common initial resources. -/
theorem runtime_apply_atom_observed_goal {semantic : AssemblyConcrete.RuntimeEvalState} {limit reserve : Nat}
    {arguments first rest environment : Ptr}
    (cell : AssemblyLisp.fetch semantic.eval arguments=some (first,rest)) :
    RuntimeApplyObservedGoal semantic semantic limit reserve (.atom 50) arguments environment (AssemblyLisp.atomResult first) [] := by
  intro before parent invariant count actual after events observed
  obtain ⟨dispatchAuxiliary,testAuxiliary,xorAuxiliary,countSame,stateSame,worldSame,eventsEmpty,cpu,bios⟩ :=
    apply_atom_observed_first_return parent.functionWord parent.code parent.entry parent.room.upper observed
  have post := (apply_atom_execution parent.representation.runtime.evaluation cell
    parent.functionWord parent.argumentsWord parent.code parent.entry parent.room.upper
    dispatchAuxiliary testAuxiliary xorAuxiliary).2
  have rep := runtime_spare_readonly_rep parent.representation post.representation
    (apply_atom_memory dispatchAuxiliary testAuxiliary xorAuxiliary before) post.segments
  rw [←stateSame] at post rep
  exact ⟨post,rep,eventsEmpty,worldSame,cpu,bios⟩

/-- Existing ATOM kind derives its exact50 tag before applying the uniform
actual first-return target. No arbitrary symbol is identified as ATOM. -/
theorem runtime_apply_atom_kind_observed_goal {semantic : AssemblyConcrete.RuntimeEvalState} {limit reserve symbol : Nat}
    {arguments first rest environment : Ptr} (kind : AssemblyLisp.builtinKind symbol=.atom)
    (cell : AssemblyLisp.fetch semantic.eval arguments=some (first,rest)) :
    RuntimeApplyObservedGoal semantic semantic limit reserve (.atom symbol) arguments environment (AssemblyLisp.atomResult first) [] := by
  have same := (pure_builtin_singleton_tags symbol).1 kind
  subst symbol
  exact runtime_apply_atom_observed_goal cell

end SectorLisp.X86

#print axioms SectorLisp.X86.apply_atom_observed_first_return
#print axioms SectorLisp.X86.runtime_apply_atom_observed_goal
#print axioms SectorLisp.X86.runtime_apply_atom_kind_observed_goal
