import SectorLisp.X86.PrintListTailTyped
import SectorLisp.X86.BiosCoreFirstStopExact
import SectorLisp.X86.BiosExecutionUntilInversion

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 48000000

/-- Invert an actual pinned list CPU instruction, retaining its observed AF,
same BIOS world/events and first-stop tail. -/
theorem print_list_until_cpu_head {halt : State → Prop} {count : Nat} {before out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (site : PrintListSite)
    (entry : before.ip=BitVec.ofNat 16 (printListSiteOffset site)) (active : ¬halt before)
    (run : BiosExecutionUntil halt count before out world after events) :
    ∃ auxiliary remaining, count=remaining+1 ∧
      BiosExecutionUntil halt remaining
        (RuntimeCore.execute auxiliary (printListSiteInstruction site) (printListSiteLength site) before)
        out world after events := by
  have consumed := fetch_runtime_prefix code (printListSiteOffset site) (printListSiteLength site)
    entry (by cases site <;> decide) (by cases site <;> decide)
  have decoded := print_list_site_certificate site ((fetch before).drop (printListSiteLength site))
  rw [←consumed,List.take_append_drop] at decoded
  obtain ⟨remaining,middle,cost,guard,first,tail⟩ :=
    bios_until_cpu_head decoded (bios_until_active_nonempty active run) run
  obtain ⟨auxiliary,same⟩ := print_list_site_actual code site entry (ArchitectureCore.base_step_lift first)
  rw [same] at tail
  exact ⟨auxiliary,remaining,cost,tail⟩

/-- The same actual131 trace executes MOV AL32, POP SI, TEST and JS.
The stack ceiling excludes premature outer return at each input. Actual TEST
AF is retained; the saved stack word determines the sign branch. -/
theorem print_list_bounded_until_sign {halt : State → Prop} {ceiling count : Nat}
    {before out : State} {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=131)
    (upper : (before.regs .sp).toNat+1<32768)
    (bounded : (before.regs .sp).toNat+2≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (observed : BiosExecutionUntil halt count before out world after events) :
    ∃ auxiliary remaining, count=4+remaining ∧
      BiosExecutionUntil halt remaining (printListTailSign auxiliary before) out world after events ∧
      RuntimeCodeLoaded (printListTailSign auxiliary before) ∧
      PrintListTailPost before (printListTailSign auxiliary before) ∧
      ArchitectureCore.Steps 4 before (printListTailSign auxiliary before) ∧
      BiosExecution 4 before (printListTailSign auxiliary before) world world [] := by
  obtain ⟨spaceAuxiliary,spaceCount,spaceCost,spaceTail⟩ :=
    print_list_until_cpu_head code .space entry (excluded _ (by omega)) observed
  change BiosExecutionUntil halt spaceCount (printListTailSpace before) out world after events at spaceTail
  have spaceCode : RuntimeCodeLoaded (printListTailSpace before) := code
  have spaceIp : (printListTailSpace before).ip=133 := by
    change before.ip+2=133
    rw [entry]
    rfl
  have spaceSp : (printListTailSpace before).regs .sp=before.regs .sp := rfl
  obtain ⟨restoreAuxiliary,restoreCount,restoreCost,restoreTail⟩ :=
    print_list_until_cpu_head spaceCode .restoreTail spaceIp
      (excluded _ (by rw [spaceSp]; omega)) spaceTail
  change BiosExecutionUntil halt restoreCount (printListTailRestore before) out world after events at restoreTail
  have restoreCode : RuntimeCodeLoaded (printListTailRestore before) := code
  have restoreIp : (printListTailRestore before).ip=134 := by
    change (printListTailSpace before).ip+1=134
    rw [spaceIp]
    rfl
  have restoreSp : (printListTailRestore before).regs .sp=before.regs .sp+2 := rfl
  have restoreBound : ((printListTailRestore before).regs .sp).toNat≤ceiling := by
    rw [restoreSp]
    change ((before.regs .sp).toNat+2)%65536≤ceiling
    omega
  obtain ⟨auxiliary,testCount,testCost,testTail⟩ :=
    print_list_until_cpu_head restoreCode .testTail restoreIp (excluded _ restoreBound) restoreTail
  change BiosExecutionUntil halt testCount (printListTailTest auxiliary before) out world after events at testTail
  have testCode : RuntimeCodeLoaded (printListTailTest auxiliary before) := code
  have testIp : (printListTailTest auxiliary before).ip=136 := by
    change (printListTailRestore before).ip+2=136
    rw [restoreIp]
    rfl
  have testSp : (printListTailTest auxiliary before).regs .sp=(printListTailRestore before).regs .sp := rfl
  obtain ⟨branchAuxiliary,remaining,branchCost,tail⟩ :=
    print_list_until_cpu_head testCode .nextCons testIp
      (excluded _ (by simpa only [testSp] using restoreBound)) testTail
  change BiosExecutionUntil halt remaining (printListTailSign auxiliary before) out world after events at tail
  have execution := print_list_tail_sign_execution code entry auxiliary world
  exact ⟨auxiliary,remaining,by omega,tail,execution.2.2.1,execution.2.2.2,execution.1,execution.2.1⟩

/-- For the actual nonnegative saved word, the same trace also executes JE138.
The original ZF decides NIL145 versus dotted-tail140 independently of TEST AF.
No target, successful child or output is supplied as a premise. -/
theorem print_list_bounded_until_empty {halt : State → Prop} {ceiling count : Nat}
    {before out : State} {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=131)
    (upper : (before.regs .sp).toNat+1<32768)
    (bounded : (before.regs .sp).toNat+2≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (atomBound : (loadWord before .ss (before.regs .sp)).toNat<32768)
    (observed : BiosExecutionUntil halt count before out world after events) :
    ∃ auxiliary remaining, count=5+remaining ∧
      BiosExecutionUntil halt remaining (printListTailEmpty auxiliary before) out world after events ∧
      RuntimeCodeLoaded (printListTailEmpty auxiliary before) ∧
      PrintListTailPost before (printListTailEmpty auxiliary before) ∧
      (printListTailEmpty auxiliary before).ip=
        (if loadWord before .ss (before.regs .sp)=0 then 145 else 140) ∧
      ArchitectureCore.Steps 5 before (printListTailEmpty auxiliary before) ∧
      BiosExecution 5 before (printListTailEmpty auxiliary before) world world [] := by
  obtain ⟨auxiliary,signCount,signCost,signTail,signCode,signPost,signCpu,signBios⟩ :=
    print_list_bounded_until_sign code entry upper bounded excluded observed
  have signIp : (printListTailSign auxiliary before).ip=138 := by
    simpa only [if_neg (show ¬32768≤(loadWord before .ss (before.regs .sp)).toNat from by omega)] using
      print_list_tail_sign_ip auxiliary entry
  have signBound : ((printListTailSign auxiliary before).regs .sp).toNat≤ceiling := by
    rw [signPost.stack]
    change ((before.regs .sp).toNat+2)%65536≤ceiling
    omega
  obtain ⟨branchAuxiliary,remaining,branchCost,tail⟩ :=
    print_list_until_cpu_head signCode .empty signIp (excluded _ signBound) signTail
  change BiosExecutionUntil halt remaining (printListTailEmpty auxiliary before) out world after events at tail
  have execution := print_list_tail_empty_execution code entry auxiliary world atomBound
  exact ⟨auxiliary,remaining,by omega,tail,execution.2.2.1,execution.2.2.2.1,
    execution.2.2.2.2,execution.1,execution.2.1⟩

/-- The represented saved CDR, rather than a supplied branch result, selects
four real instructions for a cons or five for an atom. The same observed
remaining execution and every original typed-dispatch post are preserved. -/
theorem print_list_bounded_until_typed {halt : State → Prop} {ceiling count next : Nat}
    {before out : State} {world after : BiosWorld} {events : List BiosEvent} {tail : Ptr}
    (code : RuntimeCodeLoaded before) (entry : before.ip=131)
    (upper : (before.regs .sp).toNat+1<32768)
    (bounded : (before.regs .sp).toNat+2≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (capacity : next<8192) (bound : PtrInHeap next tail)
    (stored : loadWord before .ss (before.regs .sp)=encodePtr tail)
    (observed : BiosExecutionUntil halt count before out world after events) :
    ∃ auxiliary remaining, count=printListTailCount tail+remaining ∧
      BiosExecutionUntil halt remaining (printListTailState auxiliary before tail) out world after events ∧
      RuntimeCodeLoaded (printListTailState auxiliary before tail) ∧
      PrintListTailPost before (printListTailState auxiliary before tail) ∧
      (printListTailState auxiliary before tail).ip=printListTailTarget tail ∧
      (printListTailState auxiliary before tail).regs .si=encodePtr tail ∧
      ArchitectureCore.Steps (printListTailCount tail) before (printListTailState auxiliary before tail) ∧
      BiosExecution (printListTailCount tail) before (printListTailState auxiliary before tail) world world [] := by
  cases tail with
  | atom offset =>
    have offsetBound : offset<32768 := bound
    have wordBound : (loadWord before .ss (before.regs .sp)).toNat<32768 := by
      rw [stored]
      change offset%65536<32768
      omega
    obtain ⟨auxiliary,remaining,cost,remainder,outCode,post,target,cpu,bios⟩ :=
      print_list_bounded_until_empty code entry upper bounded excluded wordBound observed
    have typed := print_list_tail_typed_execution code entry capacity bound stored auxiliary world
    exact ⟨auxiliary,remaining,cost,remainder,typed.2.2.1,typed.2.2.2.1,
      typed.2.2.2.2.1,typed.2.2.2.2.2,typed.1,typed.2.1⟩
  | cell address =>
    obtain ⟨auxiliary,remaining,cost,remainder,outCode,post,cpu,bios⟩ :=
      print_list_bounded_until_sign code entry upper bounded excluded observed
    have typed := print_list_tail_typed_execution code entry capacity bound stored auxiliary world
    exact ⟨auxiliary,remaining,cost,remainder,typed.2.2.1,typed.2.2.2.1,
      typed.2.2.2.2.1,typed.2.2.2.2.2,typed.1,typed.2.1⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.print_list_until_cpu_head
#print axioms SectorLisp.X86.print_list_bounded_until_sign
#print axioms SectorLisp.X86.print_list_bounded_until_empty
#print axioms SectorLisp.X86.print_list_bounded_until_typed
