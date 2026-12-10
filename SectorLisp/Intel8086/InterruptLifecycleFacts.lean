import SectorLisp.Intel8086.InterruptLifecycle

namespace SectorLisp.Intel8086
namespace InterruptLifecycle

/-- Reachable entry frames use the same architecture and device world as the
controller. Bus responses therefore do not start from an unrelated world
hidden inside an arbitrary frame. Source-only; actual remote host checking is pending. -/
def Coherent {World : Type} (state : State World) : Prop :=
  match state.phase with
  | .entering _ frame => state.machine.arch = frame.arch ∧ state.world = frame.world
  | _ => True

theorem initial_coherent {World : Type} (machine : Machine) (world : World) (inputs : Inputs) :
    Coherent (atBoundary machine world inputs) := True.intro

theorem begin_cause_coherent {World : Type} (state : State World)
    (cause : InterruptControl.Cause) (returnOffset : Word) :
    Coherent (beginCause state cause returnOffset) := ⟨rfl, rfl⟩

theorem advance_entry_coherent {World : Type} (state : State World)
    (cause : InterruptControl.Cause) (frame : InterruptBus.Frame World) :
    Coherent (advanceEntry state cause frame) := ⟨rfl, rfl⟩

theorem step_preserves_coherent {World : Type} {environment : Environment World}
    {before after : State World} {event : Event}
    (step : Step environment before event after) (coherent : Coherent before) : Coherent after := by
  cases step with
  | sampled inputs => simpa [Coherent, sample] using coherent
  | recognized cause phase running noReset decision => exact begin_cause_coherent _ _ _
  | acknowledgeStarted phase running noReset ownsBus decision =>
      simp [Coherent, beginAcknowledge]
  | firstAcknowledged returnOffset world phase noReset ownsBus response =>
      simp [Coherent, afterFirstAcknowledge]
  | secondAcknowledged returnOffset vector world phase noReset ownsBus response =>
      exact begin_cause_coherent _ _ _
  | entryBeats cause frame next beats phase noReset access execution =>
      exact advance_entry_coherent _ _ _
  | entryCompleted cause frame phase noReset finished => simp [Coherent, finishEntry]
  | nestedRecognized cause nested savedTrap phase noReset decision =>
      exact begin_cause_coherent _ _ _
  | handlerReady cause savedTrap phase noReset decision => simp [Coherent, ready]
  | sequentialReady phase running noReset decision => simp [Coherent, ready]

theorem second_vector_cannot_skip_first_cycle {World : Type} {environment : Environment World}
    {before after : State World} {returnOffset : Word} {vector : Byte}
    (phase : before.phase = .acknowledgeFirst returnOffset) :
    ¬Step environment before (.secondAcknowledged vector) after := by
  intro step
  cases step <;> simp_all

theorem cannot_recognize_another_cause_during_first_ack {World : Type}
    {environment : Environment World} {before after : State World}
    {returnOffset : Word} {cause : InterruptControl.Cause}
    (phase : before.phase = .acknowledgeFirst returnOffset) :
    ¬Step environment before (.recognized cause) after := by
  intro step
  cases step <;> simp_all

end InterruptLifecycle
end SectorLisp.Intel8086

#print axioms SectorLisp.Intel8086.InterruptLifecycle.initial_coherent
#print axioms SectorLisp.Intel8086.InterruptLifecycle.begin_cause_coherent
#print axioms SectorLisp.Intel8086.InterruptLifecycle.advance_entry_coherent
#print axioms SectorLisp.Intel8086.InterruptLifecycle.step_preserves_coherent
#print axioms SectorLisp.Intel8086.InterruptLifecycle.second_vector_cannot_skip_first_cycle
#print axioms SectorLisp.Intel8086.InterruptLifecycle.cannot_recognize_another_cause_during_first_ack
