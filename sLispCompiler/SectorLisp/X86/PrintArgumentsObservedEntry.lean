import SectorLisp.X86.PrintArgumentsCrEntry
import SectorLisp.X86.BiosCoreFirstStopExact
import SectorLisp.X86.BiosExecutionUntilInversion

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 48000000

/-- Actual159/161/163/165 instruction inversion retains the observed TEST
AF and the same first-stop tail, BIOS world, count and events. -/
theorem print_arguments_until_cpu_head {halt : State → Prop} {count : Nat} {before out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (site : PrintArgumentsSite)
    (entry : before.ip=BitVec.ofNat 16 (printArgumentsSiteOffset site)) (active : ¬halt before)
    (run : BiosExecutionUntil halt count before out world after events) :
    ∃ auxiliary remaining, count=remaining+1 ∧
      BiosExecutionUntil halt remaining
        (RuntimeCore.execute auxiliary (printArgumentsSiteInstruction site) 2 before)
        out world after events := by
  have consumed := fetch_runtime_prefix code (printArgumentsSiteOffset site) 2
    entry (by cases site <;> decide) (by cases site <;> decide)
  have decoded := print_arguments_site_certificate site ((fetch before).drop 2)
  rw [←consumed,List.take_append_drop] at decoded
  obtain ⟨remaining,middle,cost,guard,first,tail⟩ :=
    bios_until_cpu_head decoded (bios_until_active_nonempty active run) run
  obtain ⟨auxiliary,same⟩ := print_arguments_site_actual code site entry (ArchitectureCore.base_step_lift first)
  rw [same] at tail
  exact ⟨auxiliary,remaining,cost,tail⟩

/-- The actual argument marker is exchanged into DI, tested and branched.
All three inputs retain SP below the outer ceiling. The original marker word
selects165 or170; no branch target or chosen AF is an assumption. -/
theorem print_arguments_bounded_until_dispatch {halt : State → Prop} {ceiling count : Nat}
    {before out : State} {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=159)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (observed : BiosExecutionUntil halt count before out world after events) :
    ∃ auxiliary remaining, count=3+remaining ∧
      BiosExecutionUntil halt remaining (printArgumentsBranch auxiliary before) out world after events ∧
      RuntimeCodeLoaded (printArgumentsBranch auxiliary before) ∧
      PrintArgumentsControlPost before (printArgumentsBranch auxiliary before) ∧
      (printArgumentsBranch auxiliary before).ip=(if before.regs .si=0 then 165 else 170) ∧
      ArchitectureCore.Steps 3 before (printArgumentsBranch auxiliary before) ∧
      BiosExecution 3 before (printArgumentsBranch auxiliary before) world world [] := by
  obtain ⟨exchangeAuxiliary,exchangeCount,exchangeCost,exchangeTail⟩ :=
    print_arguments_until_cpu_head code .exchange entry (excluded _ bounded) observed
  change BiosExecutionUntil halt exchangeCount (printArgumentsExchange before) out world after events at exchangeTail
  have exchangeCode : RuntimeCodeLoaded (printArgumentsExchange before) := code
  have exchangeIp : (printArgumentsExchange before).ip=161 := by
    change before.ip+2=161
    rw [entry]
    rfl
  have exchangeSp : (printArgumentsExchange before).regs .sp=before.regs .sp := rfl
  obtain ⟨auxiliary,testCount,testCost,testTail⟩ :=
    print_arguments_until_cpu_head exchangeCode .testMarker exchangeIp
      (excluded _ (by simpa only [exchangeSp] using bounded)) exchangeTail
  change BiosExecutionUntil halt testCount (printArgumentsTest auxiliary before) out world after events at testTail
  have testCode : RuntimeCodeLoaded (printArgumentsTest auxiliary before) := code
  have testIp : (printArgumentsTest auxiliary before).ip=163 := by
    change (printArgumentsExchange before).ip+2=163
    rw [exchangeIp]
    rfl
  have testSp : (printArgumentsTest auxiliary before).regs .sp=before.regs .sp := rfl
  obtain ⟨branchAuxiliary,remaining,branchCost,tail⟩ :=
    print_arguments_until_cpu_head testCode .branch testIp
      (excluded _ (by simpa only [testSp] using bounded)) testTail
  change BiosExecutionUntil halt remaining (printArgumentsBranch auxiliary before) out world after events at tail
  have execution := print_arguments_dispatch_execution code entry auxiliary world
  exact ⟨auxiliary,remaining,by omega,tail,execution.2.2.1,execution.2.2.2.1,
    execution.2.2.2.2,execution.1,execution.2.1⟩

/-- A zero original marker forces the actual MOV AL13 at165 after dispatch.
The same four-instruction prefix reaches CALL167 with complete exchanged
SI/DI, code/frame and unchanged events/world, followed by the same trace. -/
theorem print_arguments_bounded_until_cr_entry {halt : State → Prop} {ceiling count : Nat}
    {before out : State} {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=159) (zero : before.regs .si=0)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (observed : BiosExecutionUntil halt count before out world after events) :
    ∃ auxiliary remaining, count=4+remaining ∧
      BiosExecutionUntil halt remaining (printArgumentsCrEntry auxiliary before) out world after events ∧
      PrintArgumentsCrEntryPost before (printArgumentsCrEntry auxiliary before) ∧
      ArchitectureCore.Steps 4 before (printArgumentsCrEntry auxiliary before) ∧
      BiosExecution 4 before (printArgumentsCrEntry auxiliary before) world world [] := by
  obtain ⟨auxiliary,branchCount,branchCost,branchTail,branchCode,branchPost,branchTarget,branchCpu,branchBios⟩ :=
    print_arguments_bounded_until_dispatch code entry bounded excluded observed
  have crIp : (printArgumentsBranch auxiliary before).ip=165 := by
    simpa only [if_pos zero] using branchTarget
  obtain ⟨moveAuxiliary,remaining,moveCost,tail⟩ :=
    print_arguments_until_cpu_head branchCode .cr crIp
      (excluded _ (by simpa only [branchPost.registers .sp (by decide) (by decide)] using bounded)) branchTail
  change BiosExecutionUntil halt remaining (printArgumentsCrEntry auxiliary before) out world after events at tail
  have execution := print_arguments_cr_entry_execution code entry zero auxiliary world
  exact ⟨auxiliary,remaining,by omega,tail,execution.2.2,execution.1,execution.2.1⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.print_arguments_until_cpu_head
#print axioms SectorLisp.X86.print_arguments_bounded_until_dispatch
#print axioms SectorLisp.X86.print_arguments_bounded_until_cr_entry
