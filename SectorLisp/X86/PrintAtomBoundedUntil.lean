import SectorLisp.X86.PrintAtomDispatch
import SectorLisp.X86.BiosCoreFirstStopExact
import SectorLisp.X86.BiosExecutionUntilInversion

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

/-- Invert one actual name-loop instruction and retain its real AF choice,
world/events and first-stop tail. Code/active entry are the only head facts. -/
theorem print_atom_until_cpu_head {halt : State → Prop} {count : Nat} {before out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (site : PrintAtomSite)
    (entry : before.ip=BitVec.ofNat 16 (printAtomSiteOffset site)) (active : ¬halt before)
    (run : BiosExecutionUntil halt count before out world after events) :
    ∃ auxiliary remaining, count=remaining+1 ∧
      BiosExecutionUntil halt remaining
        (RuntimeCore.execute auxiliary (printAtomSiteInstruction site) (printAtomSiteLength site) before)
        out world after events := by
  have consumed := fetch_runtime_prefix code (printAtomSiteOffset site) (printAtomSiteLength site)
    entry (by cases site <;> decide) (by cases site <;> decide)
  have decoded := print_atom_site_certificate site ((fetch before).drop (printAtomSiteLength site))
  rw [←consumed,List.take_append_drop] at decoded
  obtain ⟨remaining,middle,cost,guard,first,tail⟩ :=
    bios_until_cpu_head decoded (bios_until_active_nonempty active run) run
  obtain ⟨auxiliary,same⟩ := print_atom_site_actual code site entry (ArchitectureCore.base_step_lift first)
  rw [same] at tail
  exact ⟨auxiliary,remaining,cost,tail⟩

/-- TEST AL/AL and JNE retain the actual TEST AF. Intermediate SP is unchanged;
the actual ZF determines167/179 through the already proved instruction post. -/
theorem print_byte_bounded_until_dispatch {halt : State → Prop} {ceiling count : Nat}
    {before out : State} {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=175)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (run : BiosExecutionUntil halt count before out world after events) :
    ∃ auxiliary remaining, count=2+remaining ∧
      BiosExecutionUntil halt remaining (printByteDispatch auxiliary before) out world after events ∧
      RuntimeCodeLoaded (printByteDispatch auxiliary before) ∧
      PrintAtomControlFrame before (printByteDispatch auxiliary before) := by
  obtain ⟨auxiliary,testCount,testCost,testTail⟩ :=
    print_atom_until_cpu_head code .byteTest entry (excluded before bounded) run
  change BiosExecutionUntil halt testCount (printByteTest auxiliary before) out world after events at testTail
  have testCode : RuntimeCodeLoaded (printByteTest auxiliary before) := code
  have testIp : (printByteTest auxiliary before).ip=177 := by
    change before.ip+2=177
    rw [entry]
    rfl
  have testSp : (printByteTest auxiliary before).regs .sp=before.regs .sp := rfl
  obtain ⟨branchAuxiliary,remaining,branchCost,tail⟩ :=
    print_atom_until_cpu_head testCode .loopBranch testIp
      (excluded _ (by simpa only [testSp] using bounded)) testTail
  change BiosExecutionUntil halt remaining (printByteDispatch auxiliary before) out world after events at tail
  have execution := print_byte_dispatch_execution code entry auxiliary world
  exact ⟨auxiliary,remaining,by omega,tail,execution.2.1,execution.2.2⟩

/-- TEST SI/JS likewise retains its actual independent AF and control frame,
without assuming the pointer sign or a desired list/name branch. -/
theorem print_pointer_bounded_until_dispatch {halt : State → Prop} {ceiling count : Nat}
    {before out : State} {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=170)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (run : BiosExecutionUntil halt count before out world after events) :
    ∃ auxiliary remaining, count=2+remaining ∧
      BiosExecutionUntil halt remaining (printPointerDispatch auxiliary before) out world after events ∧
      RuntimeCodeLoaded (printPointerDispatch auxiliary before) ∧
      PrintAtomControlFrame before (printPointerDispatch auxiliary before) := by
  obtain ⟨auxiliary,testCount,testCost,testTail⟩ :=
    print_atom_until_cpu_head code .pointerTest entry (excluded before bounded) run
  change BiosExecutionUntil halt testCount (printPointerTest auxiliary before) out world after events at testTail
  have testCode : RuntimeCodeLoaded (printPointerTest auxiliary before) := code
  have testIp : (printPointerTest auxiliary before).ip=172 := by
    change before.ip+2=172
    rw [entry]
    rfl
  have testSp : (printPointerTest auxiliary before).regs .sp=before.regs .sp := rfl
  obtain ⟨branchAuxiliary,remaining,branchCost,tail⟩ :=
    print_atom_until_cpu_head testCode .listBranch testIp
      (excluded _ (by simpa only [testSp] using bounded)) testTail
  change BiosExecutionUntil halt remaining (printPointerDispatch auxiliary before) out world after events at tail
  have execution := print_pointer_dispatch_execution code entry auxiliary world
  exact ⟨auxiliary,remaining,by omega,tail,execution.2.1,execution.2.2⟩

/-- Actual LODSB174/TEST175/JNE177 prefix reads the original memory byte and
retains the observed TEST AF, complete byte/register/control post and same
remaining guarded execution. No supplied byte, selected branch or endpoint. -/
theorem print_atom_bounded_until_byte {halt : State → Prop} {ceiling count : Nat}
    {before out : State} {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=174)
    (direction : before.flags.direction=false)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (run : BiosExecutionUntil halt count before out world after events) :
    ∃ auxiliary remaining, count=3+remaining ∧
      BiosExecutionUntil halt remaining (printAtomByte auxiliary before) out world after events ∧
      PrintAtomBytePost before (printAtomByte auxiliary before) := by
  obtain ⟨loadAuxiliary,loadCount,loadCost,loadTail⟩ :=
    print_atom_until_cpu_head code .load entry (excluded before bounded) run
  change BiosExecutionUntil halt loadCount (printAtomLoad before) out world after events at loadTail
  have loaded := print_atom_load_post code entry direction
  have loadSp : (printAtomLoad before).regs .sp=before.regs .sp :=
    loaded.registers .sp (by decide) (by decide)
  obtain ⟨auxiliary,remaining,dispatchCost,tail,dispatchCode,frame⟩ :=
    print_byte_bounded_until_dispatch loaded.code loaded.entry
      (by simpa only [loadSp] using bounded) excluded loadTail
  change BiosExecutionUntil halt remaining (printAtomByte auxiliary before) out world after events at tail
  exact ⟨auxiliary,remaining,by omega,tail,(print_atom_byte_execution code entry direction auxiliary world).2.2⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.print_atom_until_cpu_head
#print axioms SectorLisp.X86.print_byte_bounded_until_dispatch
#print axioms SectorLisp.X86.print_pointer_bounded_until_dispatch
#print axioms SectorLisp.X86.print_atom_bounded_until_byte
