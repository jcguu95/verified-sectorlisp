import SectorLisp.X86.BiosExecutionUntilInversion

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

/-- A successful existing FullCore instruction decodes as an interpreter CPU
instruction for every auxiliary choice. Any first-stop execution at its active
entry therefore takes that exact instruction and retains the same remaining
world/events. No desired successor or instruction count is assumed by the
execution: the fetched FullCore step supplies the exact successor. -/
theorem bios_until_full_cpu_head {halt : State → Prop} {count : Nat}
    {before expected out : State} {world after : BiosWorld} {events : List BiosEvent}
    (instruction : FullCore.step before=some expected) (active : ¬halt before)
    (run : BiosExecutionUntil halt count before out world after events) :
    ∃ remaining : Nat, count=remaining+1 ∧
      BiosExecutionUntil halt remaining expected out world after events := by
  have nonempty : count≠0 := by
    intro zero
    have same := (bios_execution_zero_count (bios_until_raw run) zero).1
    apply active
    rw [same]
    exact bios_until_stopped run
  have original := ArchitectureCore.full_step_all_choices instruction false
  cases decoded : RuntimeCore.decode (fetch before) with
  | none => simp [RuntimeCore.stepWithAuxiliary,decoded] at original
  | some pair =>
    rcases pair with ⟨operation,length⟩
    obtain ⟨remaining,middle,cost,guard,first,tail⟩ := bios_until_cpu_head decoded nonempty run
    have same : middle=expected :=
      ArchitectureCore.full_step_exact instruction (ArchitectureCore.base_step_lift first)
    rw [same] at tail
    exact ⟨remaining,cost,tail⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.bios_until_full_cpu_head
