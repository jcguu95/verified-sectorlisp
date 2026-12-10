import SectorLisp.Intel8086.InterruptLifecycleFacts

namespace SectorLisp.Intel8086
namespace InterruptLifecycle

/-- RAM consistency is a representation invariant for the explicit platform
world, not an expected CPU or Lisp endpoint. A device operation may change
RAM; the CPU snapshot must be refreshed from its actual resulting world. -/
def PlatformConsistent {World : Type} (environment : Environment World) (state : State World) : Prop :=
  state.machine.arch.memory = environment.platform.ram state.world ∧ Coherent state

theorem entry_step_preserves_ram {World : Type} {platform : OperandBus.Platform World}
    {before after : InterruptBus.Frame World} {beats : List BusAccess.Beat}
    (step : InterruptBus.Step platform before beats after)
    (consistent : before.arch.memory = platform.ram before.world) :
    after.arch.memory = platform.ram after.world := by
  cases step <;>
    simp_all [InterruptBus.afterPush, InterruptBus.disableControl,
      InterruptBus.afterReadCS, InterruptBus.afterReadIP, OperandBus.refresh]

theorem initial_platform_consistent {World : Type} (environment : Environment World)
    (machine : Machine) (world : World) (inputs : Inputs)
    (ram : machine.arch.memory = environment.platform.ram world) :
    PlatformConsistent environment (atBoundary machine world inputs) :=
  ⟨ram, initial_coherent _ _ _⟩

theorem entry_frame_consistent {World : Type} {environment : Environment World}
    {state : State World} {cause : InterruptControl.Cause} {frame : InterruptBus.Frame World}
    (consistent : PlatformConsistent environment state)
    (phase : state.phase = .entering cause frame) :
    frame.arch.memory = environment.platform.ram frame.world := by
  obtain ⟨ram, coherent⟩ := consistent
  unfold Coherent at coherent
  rw [phase] at coherent
  rw [←coherent.1, ←coherent.2]
  exact ram

theorem begin_preserves_platform {World : Type} {environment : Environment World}
    (state : State World) (cause : InterruptControl.Cause) (returnOffset : Word)
    (consistent : PlatformConsistent environment state) :
    PlatformConsistent environment (beginCause state cause returnOffset) :=
  ⟨consistent.1, begin_cause_coherent _ _ _⟩

theorem step_preserves_platform {World : Type} {environment : Environment World}
    {before after : State World} {event : Event}
    (step : Step environment before event after)
    (consistent : PlatformConsistent environment before) : PlatformConsistent environment after := by
  have coherent := step_preserves_coherent step consistent.2
  refine ⟨?_, coherent⟩
  cases step with
  | sampled inputs => exact consistent.1
  | recognized cause phase running noReset decision => exact consistent.1
  | acknowledgeStarted phase running noReset ownsBus decision => exact consistent.1
  | firstAcknowledged returnOffset world phase noReset ownsBus response => rfl
  | secondAcknowledged returnOffset vector world phase noReset ownsBus response => rfl
  | entryBeats cause frame next beats phase noReset access execution =>
      exact entry_step_preserves_ram execution (entry_frame_consistent consistent phase)
  | entryCompleted cause frame phase noReset finished =>
      exact entry_frame_consistent consistent phase
  | nestedRecognized cause nested savedTrap phase noReset decision => exact consistent.1
  | handlerReady cause savedTrap phase noReset decision => exact consistent.1
  | sequentialReady phase running noReset decision => exact consistent.1

end InterruptLifecycle
end SectorLisp.Intel8086

#print axioms SectorLisp.Intel8086.InterruptLifecycle.entry_step_preserves_ram
#print axioms SectorLisp.Intel8086.InterruptLifecycle.initial_platform_consistent
#print axioms SectorLisp.Intel8086.InterruptLifecycle.entry_frame_consistent
#print axioms SectorLisp.Intel8086.InterruptLifecycle.begin_preserves_platform
#print axioms SectorLisp.Intel8086.InterruptLifecycle.step_preserves_platform
