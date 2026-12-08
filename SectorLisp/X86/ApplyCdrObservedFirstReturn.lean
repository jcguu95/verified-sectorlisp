import SectorLisp.X86.CdrBuiltinObserved
import SectorLisp.X86.ApplyCdr
import SectorLisp.X86.RuntimePureFrames
import SectorLisp.X86.RuntimeObservedGoals

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- Arbitrary actual CDR Apply first return executes the initial TEST/JNS2,
low builtin header4, CDR comparisons8 and SCASW/MOV/RET3. Actual TEST AF is retained.
Seventeen steps, complete endpoint, world/events and both models are conclusions. -/
theorem apply_cdr_observed_first_return {count symbol : Nat} {before actual : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (word : before.regs .ax=encodePtr (.atom symbol)) (kind : AssemblyLisp.builtinKind symbol=.cdr) (code : RuntimeCodeLoaded before) (entry : before.ip=334)
    (upper : (before.regs .sp).toNat+1<32768)
    (observed : BiosExecutionUntil
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before actual world after events) :
    ∃ auxiliary, count=17 ∧ actual=applyCdrRun auxiliary before ∧ after=world ∧ events=[] ∧
      ArchitectureCore.Steps count before actual ∧ BiosExecution count before actual world after events := by
  have excluded : ∀ current : State, (current.regs .sp).toNat≤(before.regs .sp).toNat →
      ¬(before.regs .sp).toNat<(current.regs .sp).toNat := by
    intro current bounded
    omega
  obtain ⟨tagBound,notPrint,notRead,notCar⟩ := builtin_cdr_kind_bounds kind
  have low : symbol≤50 := by omega
  have notAtom : symbol≠50 := by omega
  obtain ⟨auxiliary,tailCount,headerCost,tail,tailCode,dispatchFrame,headerFrame,headerIp⟩ :=
    apply_builtin_bounded_until_header (symbol := symbol) word low code entry (Nat.le_refl _) excluded observed
  have tailWord : (builtinHeader4 (applyDispatch auxiliary before)).regs .ax=encodePtr (.atom symbol) :=
    (headerFrame.registers .ax (by decide)).trans ((congrFun dispatchFrame.registers .ax).trans word)
  have tailSp : (builtinHeader4 (applyDispatch auxiliary before)).regs .sp=before.regs .sp :=
    (headerFrame.registers .sp (by decide)).trans (congrFun dispatchFrame.registers .sp)
  have tailIp : (builtinHeader4 (applyDispatch auxiliary before)).ip=260 := by
    have encoded : (builtinHeader4 (applyDispatch auxiliary before)).ip = (260#16) := by
      simpa only [if_neg notAtom] using headerIp
    exact encoded.trans (by decide)
  have firstTail : BiosExecutionUntil
      (fun current => ((builtinHeader4 (applyDispatch auxiliary before)).regs .sp).toNat<
        (current.regs .sp).toNat) tailCount (builtinHeader4 (applyDispatch auxiliary before))
      actual world after events := by
    simpa only [tailSp] using tail
  obtain ⟨tailCost,same,worldSame,eventsEmpty,tailCpu,tailBios⟩ :=
    cdr_builtin_observed_first_return tailWord kind tailCode tailIp (by simpa only [tailSp] using upper) firstTail
  have stateSame : actual=applyCdrRun auxiliary before := same
  exact ⟨auxiliary,by omega,stateSame,worldSame,eventsEmpty,bios_until_steps observed,bios_until_raw observed⟩

/-- CDR's current argument fetch and its cdr fetch determine the returned
value. The uniform actual first-return goal has complete original caller,
heap/name/cache/spare, exact empty events and unchanged world for every run. -/
theorem runtime_apply_cdr_observed_goal {semantic : AssemblyConcrete.RuntimeEvalState} {limit reserve symbol : Nat}
    {arguments first rest value other environment : Ptr}
    (kind : AssemblyLisp.builtinKind symbol=.cdr)
    (cell : AssemblyLisp.fetch semantic.eval arguments=some (first,rest))
    (firstCell : AssemblyLisp.fetch semantic.eval first=some (value,other)) :
    RuntimeApplyObservedGoal semantic semantic limit reserve (.atom symbol) arguments environment other [] := by
  intro before parent invariant count actual after events observed
  obtain ⟨auxiliary,countSame,stateSame,worldSame,eventsEmpty,cpu,bios⟩ :=
    apply_cdr_observed_first_return parent.functionWord kind parent.code parent.entry parent.room.upper observed
  have post := (apply_cdr_execution parent.representation.runtime.evaluation cell firstCell
    parent.functionWord parent.argumentsWord kind parent.direction parent.code parent.entry parent.room.upper auxiliary).2
  have rep := runtime_spare_readonly_rep parent.representation post.representation
    (apply_cdr_memory auxiliary before) post.segments
  rw [←stateSame] at post rep
  exact ⟨post,rep,eventsEmpty,worldSame,cpu,bios⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.apply_cdr_observed_first_return
#print axioms SectorLisp.X86.runtime_apply_cdr_observed_goal
