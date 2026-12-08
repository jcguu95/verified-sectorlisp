import SectorLisp.X86.CarBuiltinObserved
import SectorLisp.X86.ApplyCar
import SectorLisp.X86.RuntimePureFrames
import SectorLisp.X86.RuntimeObservedGoals

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- Arbitrary actual CAR Apply first return executes the initial TEST/JNS2,
low builtin header4, CAR comparisons6 and MOV/RET2. Actual TEST AF is retained.
Fourteen steps, complete endpoint, world/events and both models are conclusions. -/
theorem apply_car_observed_first_return {count : Nat} {before actual : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (word : before.regs .ax=34) (code : RuntimeCodeLoaded before) (entry : before.ip=334)
    (upper : (before.regs .sp).toNat+1<32768)
    (observed : BiosExecutionUntil
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before actual world after events) :
    ∃ auxiliary, count=14 ∧ actual=applyCarRun auxiliary before ∧ after=world ∧ events=[] ∧
      ArchitectureCore.Steps count before actual ∧ BiosExecution count before actual world after events := by
  have excluded : ∀ current : State, (current.regs .sp).toNat≤(before.regs .sp).toNat →
      ¬(before.regs .sp).toNat<(current.regs .sp).toNat := by
    intro current bounded
    omega
  obtain ⟨auxiliary,tailCount,headerCost,tail,tailCode,dispatchFrame,headerFrame,headerIp⟩ :=
    apply_builtin_bounded_until_header (symbol := 34) word (by decide) code entry (Nat.le_refl _) excluded observed
  have tailWord : (builtinHeader4 (applyDispatch auxiliary before)).regs .ax=34 :=
    (headerFrame.registers .ax (by decide)).trans ((congrFun dispatchFrame.registers .ax).trans word)
  have tailSp : (builtinHeader4 (applyDispatch auxiliary before)).regs .sp=before.regs .sp :=
    (headerFrame.registers .sp (by decide)).trans (congrFun dispatchFrame.registers .sp)
  have tailIp : (builtinHeader4 (applyDispatch auxiliary before)).ip=260 := by
    simpa using headerIp
  have firstTail : BiosExecutionUntil
      (fun current => ((builtinHeader4 (applyDispatch auxiliary before)).regs .sp).toNat<
        (current.regs .sp).toNat) tailCount (builtinHeader4 (applyDispatch auxiliary before))
      actual world after events := by
    simpa only [tailSp] using tail
  obtain ⟨tailCost,same,worldSame,eventsEmpty,tailCpu,tailBios⟩ :=
    car_builtin_observed_first_return tailWord tailCode tailIp (by simpa only [tailSp] using upper) firstTail
  have stateSame : actual=applyCarRun auxiliary before := same
  exact ⟨auxiliary,by omega,stateSame,worldSame,eventsEmpty,bios_until_steps observed,bios_until_raw observed⟩

/-- CAR's current argument fetch and its head fetch determine the returned
value. The uniform actual first-return goal has complete original caller,
heap/name/cache/spare, exact empty events and unchanged world for every run. -/
theorem runtime_apply_car_observed_goal {semantic : AssemblyConcrete.RuntimeEvalState} {limit reserve : Nat}
    {arguments first rest value other environment : Ptr}
    (cell : AssemblyLisp.fetch semantic.eval arguments=some (first,rest))
    (firstCell : AssemblyLisp.fetch semantic.eval first=some (value,other)) :
    RuntimeApplyObservedGoal semantic semantic limit reserve (.atom 34) arguments environment value [] := by
  intro before parent invariant count actual after events observed
  obtain ⟨auxiliary,countSame,stateSame,worldSame,eventsEmpty,cpu,bios⟩ :=
    apply_car_observed_first_return parent.functionWord parent.code parent.entry parent.room.upper observed
  have post := (apply_car_execution parent.representation.runtime.evaluation cell firstCell
    parent.functionWord parent.argumentsWord parent.code parent.entry parent.room.upper auxiliary).2
  have rep := runtime_spare_readonly_rep parent.representation post.representation
    (apply_car_memory auxiliary before) post.segments
  rw [←stateSame] at post rep
  exact ⟨post,rep,eventsEmpty,worldSame,cpu,bios⟩

/-- The existing semantic CAR kind singles out34, preserving the exact
assembly dispatch rather than a separate primitive-result specification. -/
theorem runtime_apply_car_kind_observed_goal {semantic : AssemblyConcrete.RuntimeEvalState} {limit reserve symbol : Nat}
    {arguments first rest value other environment : Ptr} (kind : AssemblyLisp.builtinKind symbol=.car)
    (cell : AssemblyLisp.fetch semantic.eval arguments=some (first,rest))
    (firstCell : AssemblyLisp.fetch semantic.eval first=some (value,other)) :
    RuntimeApplyObservedGoal semantic semantic limit reserve (.atom symbol) arguments environment value [] := by
  have same := (pure_builtin_singleton_tags symbol).2 kind
  subst symbol
  exact runtime_apply_car_observed_goal cell firstCell

end SectorLisp.X86

#print axioms SectorLisp.X86.apply_car_observed_first_return
#print axioms SectorLisp.X86.runtime_apply_car_observed_goal
#print axioms SectorLisp.X86.runtime_apply_car_kind_observed_goal
