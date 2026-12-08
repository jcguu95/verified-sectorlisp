import SectorLisp.X86.RuntimeObservedGoals
import SectorLisp.X86.EvalRuntimeBaseBios
import SectorLisp.X86.BiosCoreFirstStopExact
import SectorLisp.X86.BiosExecutionUntilInversion

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- Consume one actual pinned Eval atom instruction without selecting its AF.
The same first-stop tail, original world and events survive inversion. -/
theorem eval_atom_until_cpu_head {halt : State → Prop} {count : Nat} {before out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (site : EvalAtomSite)
    (entry : before.ip=BitVec.ofNat 16 (evalAtomSiteOffset site)) (active : ¬halt before)
    (observed : BiosExecutionUntil halt count before out world after events) :
    ∃ auxiliary remaining, count=remaining+1 ∧
      BiosExecutionUntil halt remaining
        (RuntimeCore.execute auxiliary (evalAtomSiteInstruction site) (evalAtomSiteLength site) before)
        out world after events := by
  obtain ⟨remaining,middle,cost,guard,first,tail⟩ :=
    bios_until_cpu_head (eval_atom_site_decoded code site entry)
      (bios_until_active_nonempty active observed) observed
  obtain ⟨auxiliary,same⟩ := eval_atom_site_cases code site entry (ArchitectureCore.base_step_lift first)
  rw [same] at tail
  exact ⟨auxiliary,remaining,cost,tail⟩

/-- An arbitrary actual first return of NIL must consume TEST409/JZ411/RET468.
The observed AF is retained. SP does not cross the caller ceiling until RET;
its nonwrapping increment forces an empty stopped tail. Three steps, endpoint,
unchanged world and empty events are conclusions, never input budgets. -/
theorem eval_nil_observed_first_return {count : Nat} {before actual : State}
    {world next : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=409) (nil : before.regs .ax=0)
    (upper : (before.regs .sp).toNat+1<32768)
    (observed : BiosExecutionUntil
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before actual world next events) :
    ∃ auxiliary, count=3 ∧ actual=evalAtomNil auxiliary before ∧ next=world ∧ events=[] ∧
      ArchitectureCore.Steps count before actual ∧ BiosExecution count before actual world next events := by
  obtain ⟨auxiliary,testCount,testCost,testTail⟩ :=
    eval_atom_until_cpu_head code .test entry (by simp) observed
  change BiosExecutionUntil _ testCount (evalAtomTest auxiliary before) actual world next events at testTail
  have testFrame := eval_atom_test_frame auxiliary before
  have testCode : RuntimeCodeLoaded (evalAtomTest auxiliary before) := by
    intro index inside
    simpa only [testFrame.memory,testFrame.segments] using code index inside
  obtain ⟨branchAuxiliary,branchCount,branchCost,branchTail⟩ :=
    eval_atom_until_cpu_head testCode .nilBranch (eval_atom_test_ip auxiliary entry)
      (by simpa only [congrFun testFrame.registers .sp] using Nat.lt_irrefl (before.regs .sp).toNat) testTail
  rw [eval_atom_base_action .nilBranch (by decide) _ branchAuxiliary] at branchTail
  change BiosExecutionUntil _ branchCount (evalAtomZero auxiliary before) actual world next events at branchTail
  have branchFrame := eval_atom_zero_frame auxiliary before
  have branchCode : RuntimeCodeLoaded (evalAtomZero auxiliary before) := by
    intro index inside
    simpa only [branchFrame.memory,branchFrame.segments] using code index inside
  have zero : (evalAtomTest auxiliary before).flags.zero=true :=
    ((eval_atom_test_flags auxiliary before).1).2 nil
  have branchIp : (evalAtomZero auxiliary before).ip=468 := by
    have encoded : (evalAtomZero auxiliary before).ip=BitVec.ofNat 16 468 := by
      simpa only [zero,if_true] using eval_atom_zero_ip auxiliary entry
    exact encoded.trans (by decide)
  obtain ⟨retAuxiliary,remaining,retCost,tail⟩ :=
    eval_atom_until_cpu_head branchCode .ret branchIp
      (by simpa only [congrFun branchFrame.registers .sp] using Nat.lt_irrefl (before.regs .sp).toNat) branchTail
  rw [eval_atom_base_action .ret (by decide) _ retAuxiliary] at tail
  change BiosExecutionUntil _ remaining (evalAtomNil auxiliary before) actual world next events at tail
  have returned := eval_atom_ret_result (evalAtomZero auxiliary before)
  have sp : (evalAtomNil auxiliary before).regs .sp=before.regs .sp+2 := by
    exact returned.2.2.1.trans (congrArg (fun word : Word => word+2) (congrFun branchFrame.registers .sp))
  have crossed : (before.regs .sp).toNat<((evalAtomNil auxiliary before).regs .sp).toNat := by
    rw [sp]
    change (before.regs .sp).toNat < ((before.regs .sp).toNat+2)%65536
    have noWrap : (before.regs .sp).toNat+2<65536 := by omega
    rw [Nat.mod_eq_of_lt noWrap]
    omega
  have stopped := bios_until_at_stop tail crossed
  have countSame : count=3 := by have remainingZero := stopped.1; omega
  have stateSame : actual=evalAtomNil auxiliary before := stopped.2.1.symm
  have worldSame : next=world := stopped.2.2.1.symm
  have eventsEmpty : events=[] := stopped.2.2.2
  refine ⟨auxiliary,countSame,stateSame,worldSame,eventsEmpty,?_,bios_until_raw observed⟩
  rw [countSame,stateSame]
  exact eval_atom_nil_steps code entry nil auxiliary

/-- NIL discharges the universal four-procedure target from the common
initial entry. Every observed endpoint/count is accepted; full caller return,
heap/name/cache/spare representation and exact world/events follow from the
actual three-step prefix. No firmware or recursive machine hypothesis. -/
theorem runtime_eval_nil_observed_goal {semantic : AssemblyConcrete.RuntimeEvalState} {limit reserve : Nat} {environment : Ptr} :
    RuntimeEvalObservedGoal semantic semantic limit reserve (.atom 0) environment (.atom 0) [] := by
  intro before parent invariant count actual next actualEvents observed
  have nil : before.regs .ax=0 := by
    have encoded : before.regs .ax=BitVec.ofNat 16 0 := by
      simpa only [encodePtr] using parent.expressionWord
    exact encoded.trans (by decide)
  obtain ⟨auxiliary,countSame,stateSame,worldSame,eventsEmpty,steps,bios⟩ :=
    eval_nil_observed_first_return parent.code parent.entry nil parent.room.upper observed
  have post := eval_nil_post parent.representation.runtime.evaluation nil auxiliary
  have outputEval := eval_memory_assoc parent.representation.runtime.evaluation post
  have procedure := eval_readonly_procedure_post parent.code post outputEval
  have outputRep := runtime_spare_readonly_rep parent.representation outputEval post.memory post.segments
  rw [←stateSame] at procedure outputRep
  exact ⟨procedure,outputRep,eventsEmpty,worldSame,steps,bios⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.eval_atom_until_cpu_head
#print axioms SectorLisp.X86.eval_nil_observed_first_return
#print axioms SectorLisp.X86.runtime_eval_nil_observed_goal
