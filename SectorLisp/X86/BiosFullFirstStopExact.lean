import SectorLisp.X86.BiosCoreFirstStopExact

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 48000000

private theorem full_first_stop_decode {before expected : State}
    (original : FullCore.step before=some expected) :
    ∃ instruction length, RuntimeCore.decode (fetch before)=some (instruction,length) := by
  have recognized := ArchitectureCore.full_step_all_choices original false
  cases decoded : RuntimeCore.decode (fetch before) with
  | none => simp [RuntimeCore.stepWithAuxiliary,decoded] at recognized
  | some pair => exact ⟨pair.1,pair.2,decoded⟩

/-- Every actual head of a proved FullCore instruction has the same endpoint
for every architectural AF choice. CPU inversion rules out a BIOS service;
the same actual first-stop tail/world/events/count are retained. -/
theorem bios_full_until_cpu_head {halt : State → Prop} {count : Nat} {before expected actual : State}
    {world next : BiosWorld} {events : List BiosEvent}
    (original : FullCore.step before=some expected) (active : ¬halt before)
    (observed : BiosExecutionUntil halt count before actual world next events) :
    ∃ remaining, count=remaining+1 ∧
      BiosExecutionUntil halt remaining expected actual world next events := by
  obtain ⟨instruction,length,decoded⟩ := full_first_stop_decode original
  obtain ⟨remaining,middle,cost,guard,first,tail⟩ :=
    bios_until_cpu_head decoded (bios_until_active_nonempty active observed) observed
  have same := ArchitectureCore.full_step_exact original (ArchitectureCore.base_step_lift first)
  rw [same] at tail
  exact ⟨remaining,cost,tail⟩

/-- A deterministic FullCore trace with independently established first-stop
boundary guards fixes every actual first-stop count, endpoint, world and event
list. This includes the SCASW/LODSW string instructions used by Assoc.
The reference witness must be proved from code and resources before use. -/
theorem bios_full_first_stop_exact {halt : State → Prop} {count : Nat}
    {before expected : State} {world : BiosWorld}
    (original : FullCore.Steps count before expected) :
    BiosExecutionUntil halt count before expected world world [] →
    ∀ {observedCount : Nat} {actual : State} {next : BiosWorld} {events : List BiosEvent},
      BiosExecutionUntil halt observedCount before actual world next events →
      observedCount=count ∧ actual=expected ∧ next=world ∧ events=[] := by
  induction original with
  | zero before =>
    intro reference observedCount actual next events observed
    have stopped : halt before := bios_until_stopped reference
    have same := bios_until_at_stop observed stopped
    exact ⟨same.1,same.2.1.symm,same.2.2.1.symm,same.2.2.2⟩
  | @succ count before middle expected instruction tail ih =>
    intro reference observedCount actual next events observed
    obtain ⟨decodedInstruction,length,decoded⟩ := full_first_stop_decode instruction
    obtain ⟨referenceCount,referenceMiddle,referenceCost,active,referenceInstruction,referenceTail⟩ :=
      bios_until_cpu_head decoded (by omega) reference
    have referenceSame := ArchitectureCore.full_step_exact instruction
      (ArchitectureCore.base_step_lift referenceInstruction)
    cases referenceSame
    have referenceCountSame : referenceCount=count := by omega
    cases referenceCountSame
    obtain ⟨remaining,cost,actualTail⟩ := bios_full_until_cpu_head instruction active observed
    have aligned := ih referenceTail actualTail
    exact ⟨by omega,aligned.2.1,aligned.2.2.1,aligned.2.2.2⟩

/-- Independently proved instruction-prefix guards and the actual stopping
endpoint discharge the reference witness. No matching observed budget or
assumed semantic output is required for the actual first-stop comparison. -/
theorem bios_full_first_stop_of_prefix {halt : State → Prop} {count observedCount : Nat}
    {before expected actual : State} {world next : BiosWorld} {events : List BiosEvent}
    (original : FullCore.Steps count before expected)
    (guarded : BiosExecutionPrefix halt count before expected world world []) (stopped : halt expected)
    (observed : BiosExecutionUntil halt observedCount before actual world next events) :
    observedCount=count ∧ actual=expected ∧ next=world ∧ events=[] :=
  bios_full_first_stop_exact original (bios_prefix_stop guarded stopped) observed

end SectorLisp.X86

#print axioms SectorLisp.X86.bios_full_until_cpu_head
#print axioms SectorLisp.X86.bios_full_first_stop_exact
#print axioms SectorLisp.X86.bios_full_first_stop_of_prefix
