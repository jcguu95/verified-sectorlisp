import SectorLisp.X86.ConsUntilCallerReturn
import SectorLisp.X86.BiosExecutionFirstStop

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- Any actual Cons240 first return has exactly six fetched instructions.
Initial ConsSpace protects later code and caller bytes from both real heap
stores. SP is unchanged through XCHG/store/store/LEA/XCHG; only the actual
nonwrapping RET crosses the caller ceiling and forces the retained tail to end. -/
theorem cons_observed_first_return {count : Nat} {before actual : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=240) (space : ConsSpace before)
    (upper : (before.regs .sp).toNat+1<32768)
    (observed : BiosExecutionUntil
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before actual world after events) :
    count=6 ∧ actual=cons6 before ∧ after=world ∧ events=[] ∧
      ArchitectureCore.Steps count before actual ∧ BiosExecution count before actual world after events := by
  obtain ⟨l1,l2,l3,l4,l5,l6⟩ := cons_runtime_loaded code space
  have ip1 : (cons1 before).ip=242 := by x86_cons_simp; rw [entry]; rfl
  have ip2 : (cons2 before).ip=244 := by x86_cons_simp; rw [entry]; rfl
  have ip3 : (cons3 before).ip=246 := by x86_cons_simp; rw [entry]; rfl
  have ip4 : (cons4 before).ip=249 := by x86_cons_simp; rw [entry]; rfl
  have ip5 : (cons5 before).ip=250 := by x86_cons_simp; rw [entry]; rfl
  have s0 : FullCore.step before=some (cons1 before) :=
    FullCore.core_step_lift (step_runtime_loaded code 240 entry (by decide) cons_window_0)
  have s1 : FullCore.step (cons1 before)=some (cons2 before) :=
    FullCore.core_step_lift (step_runtime_loaded l1 242 ip1 (by decide) cons_window_1)
  have s2 : FullCore.step (cons2 before)=some (cons3 before) :=
    FullCore.core_step_lift (step_runtime_loaded l2 244 ip2 (by decide) cons_window_2)
  have s3 : FullCore.step (cons3 before)=some (cons4 before) :=
    FullCore.core_step_lift (step_runtime_loaded l3 246 ip3 (by decide) cons_window_3)
  have s4 : FullCore.step (cons4 before)=some (cons5 before) :=
    FullCore.core_step_lift (step_runtime_loaded l4 249 ip4 (by decide) cons_window_4)
  have s5 : FullCore.step (cons5 before)=some (cons6 before) :=
    FullCore.core_step_lift (step_runtime_loaded l5 250 ip5 (by decide) cons_window_5)
  have active0 : ¬(before.regs .sp).toNat<(before.regs .sp).toNat := Nat.lt_irrefl _
  have active1 : ¬(before.regs .sp).toNat<((cons1 before).regs .sp).toNat := by
    have sp : (cons1 before).regs .sp=before.regs .sp := rfl
    simpa only [sp] using Nat.lt_irrefl (before.regs .sp).toNat
  have active2 : ¬(before.regs .sp).toNat<((cons2 before).regs .sp).toNat := by
    have sp : (cons2 before).regs .sp=before.regs .sp := rfl
    simpa only [sp] using Nat.lt_irrefl (before.regs .sp).toNat
  have active3 : ¬(before.regs .sp).toNat<((cons3 before).regs .sp).toNat := by
    have sp : (cons3 before).regs .sp=before.regs .sp := rfl
    simpa only [sp] using Nat.lt_irrefl (before.regs .sp).toNat
  have active4 : ¬(before.regs .sp).toNat<((cons4 before).regs .sp).toNat := by
    have sp : (cons4 before).regs .sp=before.regs .sp := rfl
    simpa only [sp] using Nat.lt_irrefl (before.regs .sp).toNat
  have active5 : ¬(before.regs .sp).toNat<((cons5 before).regs .sp).toNat := by
    have sp : (cons5 before).regs .sp=before.regs .sp := rfl
    simpa only [sp] using Nat.lt_irrefl (before.regs .sp).toNat
  obtain ⟨n1,cost0,tail0⟩ := bios_until_full_cpu_head s0 active0 observed
  obtain ⟨n2,cost1,tail1⟩ := bios_until_full_cpu_head s1 active1 tail0
  obtain ⟨n3,cost2,tail2⟩ := bios_until_full_cpu_head s2 active2 tail1
  obtain ⟨n4,cost3,tail3⟩ := bios_until_full_cpu_head s3 active3 tail2
  obtain ⟨n5,cost4,tail4⟩ := bios_until_full_cpu_head s4 active4 tail3
  obtain ⟨n6,cost5,tail5⟩ := bios_until_full_cpu_head s5 active5 tail4
  have crossed : (before.regs .sp).toNat<((cons6 before).regs .sp).toNat := by
    rw [cons6_regs]
    change (before.regs .sp).toNat < ((before.regs .sp).toNat + 2) % 65536
    omega
  obtain ⟨remainingZero,sameOut,sameWorld,empty⟩ := bios_until_at_stop tail5 crossed
  exact ⟨by omega,sameOut.symm,sameWorld.symm,empty,bios_until_steps observed,bios_until_raw observed⟩

/-- Independently constructed decoded Cons6 produces a real first-return
witness. No semantic result, output representation or observed completion is
assumed; code separation and nonwrapping return bounds suffice operationally. -/
theorem cons_actual_first_return_exists {before : State} (world : BiosWorld)
    (code : RuntimeCodeLoaded before) (entry : before.ip=240) (space : ConsSpace before)
    (upper : (before.regs .sp).toNat+1<32768) :
    BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      6 before (cons6 before) world world [] ∧ ArchitectureCore.Steps 6 before (cons6 before) ∧
      BiosExecution 6 before (cons6 before) world world [] := by
  have finite := RuntimeCore.core_steps_lift (cons_runtime_steps code entry space)
  have raw := bios_execution_base_steps finite world
  have crossed : (before.regs .sp).toNat<((cons6 before).regs .sp).toNat := by
    rw [cons6_regs]
    change (before.regs .sp).toNat < ((before.regs .sp).toNat + 2) % 65536
    omega
  obtain ⟨count,actual,after,events,countBound,first,cpu,bios⟩ := bios_execution_first_stop_exists (halt := fun current : State => (before.regs .sp).toNat < (current.regs .sp).toNat) raw crossed
  obtain ⟨countSame,stateSame,worldSame,eventsEmpty,actualCpu,actualBios⟩ :=
    cons_observed_first_return code entry space upper first
  rw [countSame,stateSame,worldSame,eventsEmpty] at first actualBios
  rw [countSame,stateSame] at actualCpu
  exact ⟨first,actualCpu,actualBios⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.cons_observed_first_return
#print axioms SectorLisp.X86.cons_actual_first_return_exists
