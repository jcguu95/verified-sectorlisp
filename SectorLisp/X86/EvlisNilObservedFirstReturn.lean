import SectorLisp.X86.RuntimeObservedGoals
import SectorLisp.X86.EvlisNilWorld
import SectorLisp.X86.BiosCoreFirstStopExact
import SectorLisp.X86.BiosExecutionUntilInversion

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- Recover the actual AF of a pinned Evlis CPU head and keep the same
first-stop trace, events and world. No reference output is supplied. -/
theorem evlis_until_cpu_head {halt : State → Prop} {count : Nat} {before out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (site : EvlisSite)
    (entry : before.ip=BitVec.ofNat 16 (evlisSiteOffset site)) (active : ¬halt before)
    (observed : BiosExecutionUntil halt count before out world after events) :
    ∃ auxiliary remaining, count=remaining+1 ∧
      BiosExecutionUntil halt remaining
        (RuntimeCore.execute auxiliary (evlisSiteInstruction site) (evlisSiteLength site) before)
        out world after events := by
  obtain ⟨remaining,middle,cost,guard,first,tail⟩ :=
    bios_until_cpu_head (evlis_site_decoded code site entry)
      (bios_until_active_nonempty active observed) observed
  obtain ⟨auxiliary,same⟩ := evlis_site_cases code site entry (ArchitectureCore.base_step_lift first)
  rw [same] at tail
  exact ⟨auxiliary,remaining,cost,tail⟩

/-- Every arbitrary actual NIL Evlis first return consumes TEST223/JZ225/
XCHG249/RET250. Actual TEST AF survives, while defined ZF derives the branch.
The first three instructions preserve SP; the bounded RET increment forces
an empty stopped tail. Four steps and exact endpoint/world/events follow. -/
theorem evlis_nil_observed_first_return {count : Nat} {before actual : State}
    {world next : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=223) (nil : before.regs .di=0)
    (upper : (before.regs .sp).toNat+1<32768)
    (observed : BiosExecutionUntil
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before actual world next events) :
    ∃ auxiliary, count=4 ∧ actual=evlisNil2 auxiliary before ∧ next=world ∧ events=[] ∧
      ArchitectureCore.Steps count before actual ∧ BiosExecution count before actual world next events := by
  obtain ⟨auxiliary,testCount,testCost,testTail⟩ :=
    evlis_until_cpu_head code .test entry (by simp) observed
  change BiosExecutionUntil _ testCount (evlisTest auxiliary before) actual world next events at testTail
  have testFrame := evlis_test_frame auxiliary before
  have testCode : RuntimeCodeLoaded (evlisTest auxiliary before) := code
  obtain ⟨branchAuxiliary,branchCount,branchCost,branchTail⟩ :=
    evlis_until_cpu_head testCode .empty (evlis_test_ip auxiliary entry)
      (by simpa only [congrFun testFrame.registers .sp] using Nat.lt_irrefl (before.regs .sp).toNat) testTail
  change BiosExecutionUntil _ branchCount (evlisDispatch auxiliary before) actual world next events at branchTail
  have frame := evlis_dispatch_frame auxiliary before
  have dispatchCode : RuntimeCodeLoaded (evlisDispatch auxiliary before) := by
    intro index inside
    simpa only [frame.memory,frame.segments] using code index inside
  have dispatchIp : (evlisDispatch auxiliary before).ip=249 := by
    rw [evlis_dispatch_ip auxiliary entry,(evlis_test_zero auxiliary before).mpr nil]
    rfl
  obtain ⟨valueAuxiliary,valueCount,valueCost,valueTail⟩ :=
    evlis_until_cpu_head dispatchCode .returnValue dispatchIp
      (by simpa only [congrFun frame.registers .sp] using Nat.lt_irrefl (before.regs .sp).toNat) branchTail
  change BiosExecutionUntil _ valueCount (evlisNil1 auxiliary before) actual world next events at valueTail
  have valueCode : RuntimeCodeLoaded (evlisNil1 auxiliary before) := dispatchCode
  have valueIp : (evlisNil1 auxiliary before).ip=250 := by
    change (evlisDispatch auxiliary before).ip+1=250
    rw [dispatchIp]
    rfl
  have valueSp : (evlisNil1 auxiliary before).regs .sp=before.regs .sp := by
    change (evlisDispatch auxiliary before).regs .sp=before.regs .sp
    exact congrFun frame.registers .sp
  obtain ⟨retAuxiliary,remaining,retCost,tail⟩ :=
    evlis_until_cpu_head valueCode .returnCaller valueIp
      (by simpa only [valueSp] using Nat.lt_irrefl (before.regs .sp).toNat) valueTail
  change BiosExecutionUntil _ remaining (evlisNil2 auxiliary before) actual world next events at tail
  have sp : (evlisNil2 auxiliary before).regs .sp=before.regs .sp+2 := by
    change (evlisNil1 auxiliary before).regs .sp+2=before.regs .sp+2
    rw [valueSp]
  have crossed : (before.regs .sp).toNat<((evlisNil2 auxiliary before).regs .sp).toNat := by
    rw [sp]
    change (before.regs .sp).toNat < ((before.regs .sp).toNat+2)%65536
    have noWrap : (before.regs .sp).toNat+2<65536 := by omega
    rw [Nat.mod_eq_of_lt noWrap]
    omega
  have stopped := bios_until_at_stop tail crossed
  have countSame : count=4 := by have remainingZero := stopped.1; omega
  have stateSame : actual=evlisNil2 auxiliary before := stopped.2.1.symm
  have worldSame : next=world := stopped.2.2.1.symm
  have eventsEmpty : events=[] := stopped.2.2.2
  exact ⟨auxiliary,countSame,stateSame,worldSame,eventsEmpty,bios_until_steps observed,bios_until_raw observed⟩

/-- The uniform NIL Evlis goal keeps the complete caller contract, original
heap, names, cache and inclusive spare byte interval for every actual return.
Resources come solely from the common initial entry; no machine IH/firmware. -/
theorem runtime_evlis_nil_observed_goal {semantic : AssemblyConcrete.RuntimeEvalState} {limit reserve : Nat} {environment : Ptr} :
    RuntimeEvlisObservedGoal semantic semantic limit reserve (.atom 0) environment (.atom 0) [] := by
  intro before parent invariant count actual next actualEvents observed
  have nil : before.regs .di=0 := parent.argumentsWord.trans (by decide)
  obtain ⟨auxiliary,countSame,stateSame,worldSame,eventsEmpty,steps,bios⟩ :=
    evlis_nil_observed_first_return parent.code parent.entry nil parent.room.upper observed
  have post := evlis_nil_procedure_post parent.representation.runtime.evaluation parent.code nil auxiliary
  have frame := evlis_dispatch_frame auxiliary before
  have rep := runtime_spare_readonly_rep parent.representation post.representation frame.memory frame.segments
  rw [←stateSame] at post rep
  exact ⟨post,rep,eventsEmpty,worldSame,steps,bios⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.evlis_until_cpu_head
#print axioms SectorLisp.X86.evlis_nil_observed_first_return
#print axioms SectorLisp.X86.runtime_evlis_nil_observed_goal
