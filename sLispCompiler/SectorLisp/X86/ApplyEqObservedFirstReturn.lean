import SectorLisp.X86.EqBuiltinObserved
import SectorLisp.X86.BinaryBuiltinObserved
import SectorLisp.X86.BuiltinRuntime
import SectorLisp.X86.ApplyEq
import SectorLisp.X86.RuntimePureFrames
import SectorLisp.X86.RuntimeObservedGoals

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

private theorem observed_eq_not_cons {symbol : Nat} (kind : AssemblyLisp.builtinKind symbol=.eq) : symbol≠42 := by
  intro same
  subst symbol
  simp [AssemblyLisp.builtinKind] at kind

private theorem observed_eq_runtime_append {n m : Nat} {before middle out : State}
    (first : RuntimeCore.Steps n before middle) (second : RuntimeCore.Steps m middle out) :
    RuntimeCore.Steps (n+m) before out := by
  induction first with
  | zero initial => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using RuntimeCore.Steps.succ instruction (ih second)

/-- Independent decoded Apply21 runtime constructs every EQ interval path.
Initial TEST and both XOR auxiliary choices remain independent; actual operand
loads and XOR ZF determine the branch without a semantic result oracle. -/
theorem observed_apply_eq_runtime {before : State} {symbol : Nat}
    (word : before.regs .ax=encodePtr (.atom symbol)) (kind : AssemblyLisp.builtinKind symbol=.eq)
    (code : RuntimeCodeLoaded before) (entry : before.ip=334)
    (dispatchAuxiliary firstAuxiliary lastAuxiliary : Bool) :
    RuntimeCore.Steps 21 before (applyEqRun dispatchAuxiliary firstAuxiliary lastAuxiliary before) := by
  obtain ⟨lower,upper⟩ := builtin_binary_kind_bounds (Or.inl kind)
  have notAtom : symbol≠50 := by omega
  have notCons := observed_eq_not_cons kind
  have dispatchFrame := apply_dispatch_frame dispatchAuxiliary before
  have headerFrame := builtin_header_frame (applyDispatch dispatchAuxiliary before)
  have dispatchWord := (congrFun dispatchFrame.registers .ax).trans word
  have dispatchIp := apply_atom_dispatch_ip word (by omega) entry dispatchAuxiliary
  have headerWord : (builtinHeader4 (applyDispatch dispatchAuxiliary before)).regs .ax=encodePtr (.atom symbol) :=
    (headerFrame.registers .ax (by decide)).trans dispatchWord
  have headerIp : (builtinHeader4 (applyDispatch dispatchAuxiliary before)).ip=260 := by
    simpa only [if_neg notAtom] using (builtin_header_ips dispatchWord (by omega) dispatchIp).2.2.2
  have headerCode : RuntimeCodeLoaded (builtinHeader4 (applyDispatch dispatchAuxiliary before)) := by
    intro index inside
    simpa only [headerFrame.memory,headerFrame.segments,dispatchFrame.memory,dispatchFrame.segments]
      using code index inside
  have control := binary_builtin_entry_control headerWord lower upper headerCode headerIp
  have suffixIp : (binaryBuiltinEntryRun (builtinHeader4 (applyDispatch dispatchAuxiliary before))).ip=281 := by
    simpa only [if_neg notCons] using control.2.2
  exact observed_eq_runtime_append (apply_builtin_header_runtime word (by omega) code entry dispatchAuxiliary)
    (observed_eq_runtime_append (observed_binary_builtin_entry_runtime headerWord lower upper headerCode headerIp)
      (observed_eq_tail_runtime control.1 suffixIp firstAuxiliary lastAuxiliary))

/-- An unrestricted actual EQ Apply first return has exactly21 instructions:
initial TEST/JNS2, header4, binary comparisons/argument11 and XOR tail4.
The same original guarded execution supplies all independent logical AF choices,
actual endpoint, empty events, unchanged world and both execution models. -/
theorem apply_eq_observed_first_return {count symbol : Nat} {before actual : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (word : before.regs .ax=encodePtr (.atom symbol)) (kind : AssemblyLisp.builtinKind symbol=.eq)
    (code : RuntimeCodeLoaded before) (entry : before.ip=334)
    (upper : (before.regs .sp).toNat+1<32768)
    (observed : BiosExecutionUntil
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before actual world after events) :
    ∃ dispatchAuxiliary firstAuxiliary lastAuxiliary, count=21 ∧
      actual=applyEqRun dispatchAuxiliary firstAuxiliary lastAuxiliary before ∧ after=world ∧ events=[] ∧
      ArchitectureCore.Steps count before actual ∧ BiosExecution count before actual world after events := by
  have excluded : ∀ current : State, (current.regs .sp).toNat≤(before.regs .sp).toNat →
      ¬(before.regs .sp).toNat<(current.regs .sp).toNat := by
    intro current bounded
    omega
  obtain ⟨lower,tagUpper⟩ := builtin_binary_kind_bounds (Or.inl kind)
  have notAtom : symbol≠50 := by omega
  have notCons := observed_eq_not_cons kind
  obtain ⟨dispatchAuxiliary,headerCount,headerCost,headerTail,headerCode,dispatchFrame,headerFrame,headerIp⟩ :=
    apply_builtin_bounded_until_header word (by omega) code entry (Nat.le_refl _) excluded observed
  have headerWord : (builtinHeader4 (applyDispatch dispatchAuxiliary before)).regs .ax=encodePtr (.atom symbol) :=
    (headerFrame.registers .ax (by decide)).trans ((congrFun dispatchFrame.registers .ax).trans word)
  have headerSp : (builtinHeader4 (applyDispatch dispatchAuxiliary before)).regs .sp=before.regs .sp :=
    (headerFrame.registers .sp (by decide)).trans (congrFun dispatchFrame.registers .sp)
  have headerEntry : (builtinHeader4 (applyDispatch dispatchAuxiliary before)).ip=260 := by
    have encoded : (builtinHeader4 (applyDispatch dispatchAuxiliary before)).ip=260#16 := by
      simpa only [if_neg notAtom] using headerIp
    exact encoded.trans (by decide)
  obtain ⟨suffixCount,binaryCost,suffixTail,suffixCode,binarySp,binaryIp⟩ :=
    binary_builtin_entry_bounded_until headerWord lower tagUpper headerCode headerEntry
      (by simpa only [headerSp] using Nat.le_refl (before.regs .sp).toNat) excluded headerTail
  have suffixSp : (binaryBuiltinEntryRun (builtinHeader4 (applyDispatch dispatchAuxiliary before))).regs .sp=before.regs .sp :=
    binarySp.trans headerSp
  have suffixIp : (binaryBuiltinEntryRun (builtinHeader4 (applyDispatch dispatchAuxiliary before))).ip=281 := by
    simpa only [if_neg notCons] using binaryIp
  have firstSuffix : BiosExecutionUntil
      (fun current => ((binaryBuiltinEntryRun (builtinHeader4 (applyDispatch dispatchAuxiliary before))).regs .sp).toNat<
        (current.regs .sp).toNat) suffixCount (binaryBuiltinEntryRun (builtinHeader4 (applyDispatch dispatchAuxiliary before)))
      actual world after events := by
    simpa only [suffixSp] using suffixTail
  obtain ⟨firstAuxiliary,lastAuxiliary,suffixCost,same,worldSame,eventsEmpty,suffixCpu,suffixBios⟩ :=
    eq_builtin_observed_first_return suffixCode suffixIp (by simpa only [suffixSp] using upper) firstSuffix
  have stateSame : actual=applyEqRun dispatchAuxiliary firstAuxiliary lastAuxiliary before := same
  exact ⟨dispatchAuxiliary,firstAuxiliary,lastAuxiliary,by omega,stateSame,worldSame,eventsEmpty,
    bios_until_steps observed,bios_until_raw observed⟩

/-- Both current semantic argument fetches determine EQ's encoded identity
boolean. Every actual first return preserves the complete original caller,
heap/name/cache/spare representation and has exact silent world/events. -/
theorem runtime_apply_eq_observed_goal {semantic : AssemblyConcrete.RuntimeEvalState} {limit reserve symbol : Nat}
    {arguments p tail q rest environment : Ptr}
    (kind : AssemblyLisp.builtinKind symbol=.eq)
    (first : AssemblyLisp.fetch semantic.eval arguments=some (p,tail))
    (second : AssemblyLisp.fetch semantic.eval tail=some (q,rest)) :
    RuntimeApplyObservedGoal semantic semantic limit reserve (.atom symbol) arguments environment (AssemblyLisp.eqResult p q) [] := by
  intro before parent invariant count actual after events observed
  obtain ⟨dispatchAuxiliary,firstAuxiliary,lastAuxiliary,countSame,stateSame,worldSame,eventsEmpty,cpu,bios⟩ :=
    apply_eq_observed_first_return parent.functionWord kind parent.code parent.entry parent.room.upper observed
  have post := (apply_eq_execution parent.representation.runtime.evaluation first second kind
    parent.functionWord parent.argumentsWord parent.bx parent.code parent.entry parent.room.upper
    dispatchAuxiliary firstAuxiliary lastAuxiliary).2
  have rep := runtime_spare_readonly_rep parent.representation post.representation
    (apply_eq_memory dispatchAuxiliary firstAuxiliary lastAuxiliary before) post.segments
  rw [←stateSame] at post rep
  exact ⟨post,rep,eventsEmpty,worldSame,cpu,bios⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.observed_apply_eq_runtime
#print axioms SectorLisp.X86.apply_eq_observed_first_return
#print axioms SectorLisp.X86.runtime_apply_eq_observed_goal
