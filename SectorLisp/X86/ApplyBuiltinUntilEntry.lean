import SectorLisp.X86.ApplyDispatch
import SectorLisp.X86.BuiltinMachine
import SectorLisp.X86.BiosCoreFirstStopExact
import SectorLisp.X86.BiosExecutionUntilInversion

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 48000000

/-- An actual pinned Apply334/336 CPU head retains its observed TEST AF
and the same guarded BIOS tail, count, events and world. -/
theorem apply_dispatch_until_cpu_head {halt : State → Prop} {count : Nat} {before out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (site : ApplyDispatchSite)
    (entry : before.ip=BitVec.ofNat 16 (applyDispatchSiteOffset site)) (active : ¬halt before)
    (observed : BiosExecutionUntil halt count before out world after events) :
    ∃ auxiliary remaining, count=remaining+1 ∧
      BiosExecutionUntil halt remaining
        (RuntimeCore.execute auxiliary (applyDispatchSiteInstruction site) 2 before)
        out world after events := by
  have consumed := fetch_runtime_prefix code (applyDispatchSiteOffset site) 2 entry (by decide) (by cases site <;> decide)
  have decoded := apply_dispatch_site_certificate site ((fetch before).drop 2)
  rw [←consumed,List.take_append_drop] at decoded
  obtain ⟨remaining,middle,cost,guard,first,tail⟩ :=
    bios_until_cpu_head decoded (bios_until_active_nonempty active observed) observed
  obtain ⟨auxiliary,same⟩ := apply_dispatch_site_cases code site entry (ArchitectureCore.base_step_lift first)
  rw [same] at tail
  exact ⟨auxiliary,remaining,cost,tail⟩

/-- CMP/MOV/branch builtin heads have fixed actions. The actual decoded
step supplies that action; excluded TEST/XOR sites cannot be silently fixed.
The same actual first-stop tail survives, with no firmware event inserted. -/
theorem builtin_fixed_until_cpu_head {halt : State → Prop} {count : Nat} {before out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (site : BuiltinSite)
    (entry : before.ip=BitVec.ofNat 16 (builtinSiteOffset site)) (active : ¬halt before)
    (notEqual : site ≠ .equalTest) (notAtom : site ≠ .atomTest) (notFalse : site ≠ .falseValue)
    (observed : BiosExecutionUntil halt count before out world after events) :
    ∃ remaining, count=remaining+1 ∧
      BiosExecutionUntil halt remaining
        (RuntimeCore.execute false (builtinSiteInstruction site) (builtinSiteLength site) before)
        out world after events := by
  have consumed := fetch_runtime_prefix code (builtinSiteOffset site) (builtinSiteLength site) entry
    (by cases site <;> decide) (by cases site <;> decide)
  have decoded := builtin_site_certificate site ((fetch before).drop (builtinSiteLength site))
  rw [←consumed,List.take_append_drop] at decoded
  obtain ⟨remaining,middle,cost,guard,first,tail⟩ :=
    bios_until_cpu_head decoded (bios_until_active_nonempty active observed) observed
  obtain ⟨auxiliary,same⟩ := builtin_site_cases code site entry (ArchitectureCore.base_step_lift first)
  have fixed := same.trans (builtin_site_action_fixed site auxiliary before notEqual notAtom notFalse)
  rw [fixed] at tail
  exact ⟨remaining,cost,tail⟩

/-- Actual Apply TEST/JNS takes two instructions with observed AF. Every
input preserves the original SP below the outer ceiling. Defined SF chooses
Builtin251 versus cons338, while the same real remainder is retained. -/
theorem apply_bounded_until_dispatch {halt : State → Prop} {ceiling count : Nat}
    {before out : State} {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=334)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (observed : BiosExecutionUntil halt count before out world after events) :
    ∃ auxiliary remaining, count=2+remaining ∧
      BiosExecutionUntil halt remaining (applyDispatch auxiliary before) out world after events ∧
      RuntimeCodeLoaded (applyDispatch auxiliary before) ∧ PairlisControlFrame before (applyDispatch auxiliary before) ∧
      (applyDispatch auxiliary before).ip=
        (if (applyTest auxiliary before).flags.sign then BitVec.ofNat 16 338 else BitVec.ofNat 16 251) ∧
      ArchitectureCore.Steps 2 before (applyDispatch auxiliary before) := by
  obtain ⟨auxiliary,testCount,testCost,testTail⟩ :=
    apply_dispatch_until_cpu_head code .test entry (excluded _ bounded) observed
  change BiosExecutionUntil halt testCount (applyTest auxiliary before) out world after events at testTail
  have testCode : RuntimeCodeLoaded (applyTest auxiliary before) := code
  have testSp : (applyTest auxiliary before).regs .sp=before.regs .sp := rfl
  obtain ⟨branchAuxiliary,remaining,branchCost,tail⟩ :=
    apply_dispatch_until_cpu_head testCode .branch (apply_test_ip auxiliary entry)
      (excluded _ (by simpa only [testSp] using bounded)) testTail
  change BiosExecutionUntil halt remaining (applyDispatch auxiliary before) out world after events at tail
  have frame := apply_dispatch_frame auxiliary before
  have outCode : RuntimeCodeLoaded (applyDispatch auxiliary before) := by
    intro index inside
    simpa only [frame.memory,frame.segments] using code index inside
  exact ⟨auxiliary,remaining,by omega,tail,outCode,frame,
    apply_dispatch_ip auxiliary entry,apply_dispatch_steps code entry auxiliary⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.apply_dispatch_until_cpu_head
#print axioms SectorLisp.X86.builtin_fixed_until_cpu_head
#print axioms SectorLisp.X86.apply_bounded_until_dispatch
