import SectorLisp.X86.BiosCoreTraceExact
import SectorLisp.X86.BiosExecutionUntilInversion

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

private theorem core_first_stop_decode {st expected : State}
    (original : SectorLisp.X86.step st=some expected) :
    ∃ instruction length, RuntimeCore.decode (fetch st)=some (instruction,length) := by
  have recognized := RuntimeCore.core_step_all_choices original false
  cases decoded : RuntimeCore.decode (fetch st) with
  | none => simp [RuntimeCore.stepWithAuxiliary,decoded] at recognized
  | some pair => exact ⟨pair.1,pair.2,decoded⟩

/-- At an active interpreter boundary, a complete first-stop execution cannot
have zero instruction count. This uses its actual stopped endpoint and raw
zero-count inversion, not an assumed result or chosen instruction path. -/
theorem bios_until_active_nonempty {halt : State → Prop} {count : Nat}
    {st out : State} {world after : BiosWorld} {events : List BiosEvent}
    (active : ¬halt st) (observed : BiosExecutionUntil halt count st out world after events) : count≠0 := by
  intro countZero
  have stateSame := (bios_execution_zero_count (bios_until_raw observed) countZero).1
  have stopped := bios_until_stopped observed
  rw [← stateSame] at stopped
  exact active stopped

/-- If a proved deterministic Core trace reaches its operational first stop,
any observed first-stop execution from that same input has the same count,
machine endpoint, world and empty events. The observed count is unrestricted.
The reference first-stop witness supplies boundary guards only; semantic/heap
conclusions still come from the original Core proof. Its guards must be proved
for a chosen routine boundary before applying this theorem to complete GC. -/
theorem bios_core_first_stop_exact {halt : State → Prop} {count : Nat}
    {st expected : State} {world : BiosWorld}
    (original : SectorLisp.X86.Steps count st expected) :
    BiosExecutionUntil halt count st expected world world [] →
    ∀ {observedCount : Nat} {actual : State} {after : BiosWorld} {events : List BiosEvent},
      BiosExecutionUntil halt observedCount st actual world after events →
      observedCount=count ∧ actual=expected ∧ after=world ∧ events=[] := by
  induction original with
  | zero st =>
    intro originalStopped observedCount actual after events observed
    have stopped : halt st := bios_until_stopped originalStopped
    have endpoints := bios_until_at_stop observed stopped
    exact ⟨endpoints.1,endpoints.2.1.symm,endpoints.2.2.1.symm,endpoints.2.2.2⟩
  | @succ count st middle expected instruction tail ih =>
    intro originalStopped observedCount actual after events observed
    obtain ⟨decodedInstruction,length,recognized⟩ := core_first_stop_decode instruction
    obtain ⟨referenceCount,referenceMiddle,referenceCost,active,referenceInstruction,referenceTail⟩ :=
      bios_until_cpu_head recognized (by omega) originalStopped
    have referenceSame := RuntimeCore.core_step_exact instruction referenceInstruction
    cases referenceSame
    have referenceCountSame : referenceCount=count := by omega
    cases referenceCountSame
    obtain ⟨tailCount,observedMiddle,observedCost,observedActive,actualInstruction,observedTail⟩ :=
      bios_until_cpu_head recognized (bios_until_active_nonempty active observed) observed
    have stateSame := RuntimeCore.core_step_exact instruction actualInstruction
    cases stateSame
    have aligned := ih referenceTail observedTail
    exact ⟨by omega,aligned.2.1,aligned.2.2.1,aligned.2.2.2⟩

/-- A guarded reference prefix and its actual stopping endpoint discharge the
reference first-stop witness. The comparison makes no matching-budget premise
about the observed execution; arbitrary first-stop count is a conclusion. -/
theorem bios_core_first_stop_of_prefix {halt : State → Prop} {count observedCount : Nat}
    {st expected actual : State} {world after : BiosWorld} {events : List BiosEvent}
    (original : SectorLisp.X86.Steps count st expected)
    (guarded : BiosExecutionPrefix halt count st expected world world []) (stopped : halt expected)
    (observed : BiosExecutionUntil halt observedCount st actual world after events) :
    observedCount=count ∧ actual=expected ∧ after=world ∧ events=[] :=
  bios_core_first_stop_exact original (bios_prefix_stop guarded stopped) observed

end SectorLisp.X86

#print axioms SectorLisp.X86.bios_until_active_nonempty
#print axioms SectorLisp.X86.bios_core_first_stop_exact
#print axioms SectorLisp.X86.bios_core_first_stop_of_prefix
