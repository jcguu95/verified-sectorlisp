import SectorLisp.X86.BiosExecutionPrefix

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

private theorem bios_core_instruction_decode {st expected : State}
    (original : SectorLisp.X86.step st=some expected) :
    ∃ instruction length, RuntimeCore.decode (fetch st)=some (instruction,length) := by
  have recognized := RuntimeCore.core_step_all_choices original false
  cases decoded : RuntimeCore.decode (fetch st) with
  | none => simp [RuntimeCore.stepWithAuxiliary,decoded] at recognized
  | some pair => exact ⟨pair.1,pair.2,decoded⟩

/-- Every raw observed prefix of a proved original-Core trace, at any count
up to the trace length, is silent and remains on that exact trace. CPU
inversion rules out a BIOS annotation at each decoded Core instruction;
core_step_exact covers every admitted undefined AF choice. No firmware ABI,
matching event sequence or successful observed endpoint is assumed. -/
theorem bios_core_trace_prefix {count : Nat} {st expected : State}
    (original : SectorLisp.X86.Steps count st expected) :
    ∀ {observedCount : Nat} {actual : State} {world after : BiosWorld} {events : List BiosEvent},
      observedCount≤count → BiosExecution observedCount st actual world after events →
      after=world ∧ events=[] ∧ SectorLisp.X86.Steps (count-observedCount) actual expected := by
  induction original with
  | zero st =>
    intro observedCount actual world after events bounded observed
    have countZero : observedCount=0 := by omega
    obtain ⟨stateSame,worldSame,eventSame⟩ := bios_execution_zero_count observed countZero
    cases stateSame
    exact ⟨worldSame.symm,eventSame,by simpa only [countZero,Nat.sub_self] using SectorLisp.X86.Steps.zero st⟩
  | @succ count st middle expected instruction tail ih =>
    intro observedCount actual world after events bounded observed
    by_cases countZero : observedCount=0
    · obtain ⟨stateSame,worldSame,eventSame⟩ := bios_execution_zero_count observed countZero
      cases stateSame
      exact ⟨worldSame.symm,eventSame,by simpa only [countZero,Nat.sub_zero] using SectorLisp.X86.Steps.succ instruction tail⟩
    · obtain ⟨decodedInstruction,length,recognized⟩ := bios_core_instruction_decode instruction
      obtain ⟨tailCount,observedMiddle,countEq,actualInstruction,observedTail⟩ :=
        bios_execution_cpu_head recognized countZero observed
      have stateSame := RuntimeCore.core_step_exact instruction actualInstruction
      cases stateSame
      have tailBound : tailCount≤count := by omega
      have aligned := ih tailBound observedTail
      have remaining : count+1-observedCount=count-tailCount := by omega
      exact ⟨aligned.1,aligned.2.1,by simpa only [remaining] using aligned.2.2⟩

/-- At the proved full instruction count, every raw observed execution has
both the exact machine endpoint and an unchanged world/empty event list.
This adds observable exactness to ArchitectureCore.core_trace_exact. -/
theorem bios_core_trace_exact {count : Nat} {st expected actual : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (original : SectorLisp.X86.Steps count st expected)
    (observed : BiosExecution count st actual world after events) :
    actual=expected ∧ after=world ∧ events=[] := by
  have aligned := bios_core_trace_prefix original (Nat.le_refl count) observed
  have finish : SectorLisp.X86.Steps 0 actual expected := by
    simpa only [Nat.sub_self] using aligned.2.2
  cases finish
  exact ⟨rfl,aligned.1,aligned.2.1⟩

/-- The operational prefix relation has the same silent alignment property;
its boundary guards do not require an assumed successful result. -/
theorem bios_core_operational_prefix {halt : State → Prop} {count observedCount : Nat}
    {st expected actual : State} {world after : BiosWorld} {events : List BiosEvent}
    (original : SectorLisp.X86.Steps count st expected) (bounded : observedCount≤count)
    (observed : BiosExecutionPrefix halt observedCount st actual world after events) :
    after=world ∧ events=[] ∧ SectorLisp.X86.Steps (count-observedCount) actual expected :=
  bios_core_trace_prefix original bounded (bios_prefix_raw observed)

/-- A first-stop execution at the proved exact count has the same endpoint
and observations. Equality of arbitrary stopping counts is not asserted. -/
theorem bios_core_until_exact {halt : State → Prop} {count : Nat}
    {st expected actual : State} {world after : BiosWorld} {events : List BiosEvent}
    (original : SectorLisp.X86.Steps count st expected)
    (observed : BiosExecutionUntil halt count st actual world after events) :
    actual=expected ∧ after=world ∧ events=[] :=
  bios_core_trace_exact original (bios_until_raw observed)

end SectorLisp.X86

#print axioms SectorLisp.X86.bios_core_trace_prefix
#print axioms SectorLisp.X86.bios_core_trace_exact
#print axioms SectorLisp.X86.bios_core_operational_prefix
#print axioms SectorLisp.X86.bios_core_until_exact
