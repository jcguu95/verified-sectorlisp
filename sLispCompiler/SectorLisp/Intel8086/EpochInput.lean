import SectorLisp.Intel8086.ExecutionPhases

namespace SectorLisp.Intel8086
namespace EpochInput

/-- Observable environmental and bus events. Inputs are external samples,
not desired CPU results or successful device-response assumptions. -/
inductive Event where
  | sampled (inputs : Inputs)
  | control (event : BusControl.Event)
  | response (beat : BusAccess.Beat)

/-- A data epoch may start a real CPU bus cycle or interleave external
arbitration. Completion occurs only with a response constructor below;
INTA belongs to the independent interrupt lifecycle. -/
def ControlEvent : BusControl.Event → Prop
  | .requests _ _ | .grantDma | .grantRequest0 | .grantRequest1
    | .releaseDma | .releaseRequest0 | .releaseRequest1 | .busCycleStarted => True
  | _ => False

def RequestsMatch (inputs : Inputs) : BusControl.Event → Prop
  | .requests request0 request1 =>
      request0 = inputs.request0 ∧ request1 = inputs.request1
  | _ => True

/-- Sampling changes only the latched NMI/pin history in the CPU frame.
Memory and devices change only through actual response events. -/
def sampleFrame {World : Type} (state : ExecutionPhases.State World)
    (inputs : Inputs) : ExecutionPhases.State World :=
  { state with bus := { state.bus with machine :=
      { state.bus.machine with
        pending := { state.bus.machine.pending with
          nmi := InterruptControl.latchNmi state.bus.machine.previousNmiLevel
            inputs.nmi state.bus.machine.pending.nmi }
        previousNmiLevel := inputs.nmi } } }

/-- Successful instruction/data epochs have explicit input histories.
Every step observes RESET low, including new samples. Mid-epoch RESET abort
and complete microclock refinement remain separate relations to be supplied.
A sample is an observable event; its inputs become the exact current inputs
for later HOLD and RQ/GT actions, and the final sample is returned to the
caller rather than silently discarded. -/
inductive Steps {World : Type} (platform : OperandBus.Platform World) :
    ExecutionPhases.State World → Inputs → List Event → List BusAccess.Beat →
      ExecutionPhases.State World → Inputs → Prop where
  | refl (state : ExecutionPhases.State World) (inputs : Inputs)
      (noReset : inputs.reset = false) :
      Steps platform state inputs [] [] state inputs
  | sampled (before after : ExecutionPhases.State World)
      (inputs nextInputs finalInputs : Inputs) (events : List Event)
      (beats : List BusAccess.Beat)
      (noReset : inputs.reset = false) (nextNoReset : nextInputs.reset = false)
      (dataPhase : before.phase = .data)
      (rest : Steps platform (sampleFrame before nextInputs) nextInputs
        events beats after finalInputs) :
      Steps platform before inputs (.sampled nextInputs :: events) beats after finalInputs
  | control (before middle after : ExecutionPhases.State World)
      (inputs finalInputs : Inputs) (event : BusControl.Event)
      (events : List Event) (beats : List BusAccess.Beat)
      (noReset : inputs.reset = false) (dataPhase : before.phase = .data)
      (allowed : ControlEvent event) (requests : RequestsMatch inputs event)
      (transition : BusControl.Step before.bus inputs.hold event middle.bus none)
      (phase : middle.phase = .data) (sameWorld : middle.world = before.world)
      (rest : Steps platform middle inputs events beats after finalInputs) :
      Steps platform before inputs (.control event :: events) beats after finalInputs
  | response (before after : ExecutionPhases.State World)
      (inputs finalInputs : Inputs) (completed : BusControl.State)
      (world : World) (beat : BusAccess.Beat)
      (events : List Event) (beats : List BusAccess.Beat)
      (noReset : inputs.reset = false) (dataPhase : before.phase = .data)
      (owner : before.bus.machine.busOwner = .cpu)
      (actualResponse : platform.bus.step before.world beat world)
      (cycle : BusControl.Step before.bus inputs.hold .busCycleCompleted completed none)
      (rest : Steps platform
        { phase := .data, bus := ExecutionPhases.refreshed platform completed world,
          world := world }
        inputs events beats after finalInputs) :
      Steps platform before inputs (.response beat :: events)
        (beat :: beats) after finalInputs

theorem sampleFrame_cpu_and_world {World : Type}
    (state : ExecutionPhases.State World) (inputs : Inputs) :
    (sampleFrame state inputs).world = state.world ∧
    (sampleFrame state inputs).bus.machine.arch = state.bus.machine.arch ∧
    (sampleFrame state inputs).bus.machine.locked = state.bus.machine.locked ∧
    (sampleFrame state inputs).bus.machine.prefetch = state.bus.machine.prefetch :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem sampleFrame_nmi {World : Type}
    (state : ExecutionPhases.State World) (inputs : Inputs) :
    (sampleFrame state inputs).bus.machine.pending.nmi =
      InterruptControl.latchNmi state.bus.machine.previousNmiLevel
        inputs.nmi state.bus.machine.pending.nmi ∧
    (sampleFrame state inputs).bus.machine.previousNmiLevel = inputs.nmi :=
  ⟨rfl, rfl⟩

theorem requests_use_current_inputs (inputs : Inputs) (request0 request1 : Bool)
    (matched : RequestsMatch inputs (.requests request0 request1)) :
    request0 = inputs.request0 ∧ request1 = inputs.request1 := matched

theorem steps_reset_low {World : Type} {platform : OperandBus.Platform World}
    {before after : ExecutionPhases.State World} {inputs finalInputs : Inputs}
    {events : List Event} {beats : List BusAccess.Beat}
    (steps : Steps platform before inputs events beats after finalInputs) :
    inputs.reset = false ∧ finalInputs.reset = false := by
  induction steps with
  | refl state inputs noReset => exact ⟨noReset, noReset⟩
  | sampled before after inputs nextInputs finalInputs events beats
      noReset nextNoReset dataPhase rest ih => exact ⟨noReset, ih.2⟩
  | control before middle after inputs finalInputs event events beats
      noReset dataPhase allowed requests transition phase sameWorld rest ih =>
      exact ⟨noReset, ih.2⟩
  | response before after inputs finalInputs completed world beat events beats
      noReset dataPhase owner actualResponse cycle rest ih => exact ⟨noReset, ih.2⟩

theorem steps_preserve_lock {World : Type} {platform : OperandBus.Platform World}
    {before after : ExecutionPhases.State World} {inputs finalInputs : Inputs}
    {events : List Event} {beats : List BusAccess.Beat}
    (steps : Steps platform before inputs events beats after finalInputs) :
    after.bus.machine.locked = before.bus.machine.locked := by
  induction steps with
  | refl state inputs noReset => rfl
  | sampled before after inputs nextInputs finalInputs events beats
      noReset nextNoReset dataPhase rest ih =>
      exact ih.trans (sampleFrame_cpu_and_world before nextInputs).2.2.1
  | control before middle after inputs finalInputs event events beats
      noReset dataPhase allowed requests transition phase sameWorld rest ih =>
      exact ih.trans (ExecutionPhases.arbitration_preserves_lock transition)
  | response before after inputs finalInputs completed world beat events beats
      noReset dataPhase owner actualResponse cycle rest ih =>
      change after.bus.machine.locked = completed.machine.locked at ih
      exact ih.trans (ExecutionPhases.arbitration_preserves_lock cycle)

theorem data_lock_blocks_grant {World : Type} {platform : OperandBus.Platform World}
    (prior : BusControl.State) (world : World) (raw : RawPrefixes)
    {inputs finalInputs : Inputs} {events : List Event} {beats : List BusAccess.Beat}
    {after : ExecutionPhases.State World}
    (lockPresent : ExecutionData.hasLock raw = true)
    (steps : Steps platform (ExecutionPhases.begin prior world raw)
      inputs events beats after finalInputs) :
    BusControl.grantDecision after.bus finalInputs.hold = none := by
  apply BusControl.locked_no_grant after.bus finalInputs.hold
  rw [steps_preserve_lock steps]
  exact ExecutionData.prefix_lock_active prior.machine raw lockPresent

/-- The public event trace contains exactly the actual device responses.
Control and input samples cannot silently add a device-effect beat. -/
def responseBeats : List Event → List BusAccess.Beat
  | [] => []
  | .response beat :: events => beat :: responseBeats events
  | .sampled _ :: events | .control _ :: events => responseBeats events

theorem trace_response_beats {World : Type} {platform : OperandBus.Platform World}
    {before after : ExecutionPhases.State World} {inputs finalInputs : Inputs}
    {events : List Event} {beats : List BusAccess.Beat}
    (steps : Steps platform before inputs events beats after finalInputs) :
    responseBeats events = beats := by
  induction steps with
  | refl state inputs noReset => rfl
  | sampled before after inputs nextInputs finalInputs events beats
      noReset nextNoReset dataPhase rest ih => exact ih
  | control before middle after inputs finalInputs event events beats
      noReset dataPhase allowed requests transition phase sameWorld rest ih => exact ih
  | response before after inputs finalInputs completed world beat events beats
      noReset dataPhase owner actualResponse cycle rest ih =>
      exact congrArg (fun tail => beat :: tail) ih

theorem sampled_inputs_reset_low {World : Type} {platform : OperandBus.Platform World}
    {before after : ExecutionPhases.State World} {inputs finalInputs : Inputs}
    {events : List Event} {beats : List BusAccess.Beat}
    (steps : Steps platform before inputs events beats after finalInputs) :
    ∀ sample, Event.sampled sample ∈ events → sample.reset = false := by
  induction steps with
  | refl state inputs noReset =>
      intro sample member
      simp at member
  | sampled before after inputs nextInputs finalInputs events beats
      noReset nextNoReset dataPhase rest ih =>
      intro sample member
      simp only [List.mem_cons] at member
      rcases member with head | tail
      · cases head
        exact nextNoReset
      · exact ih sample tail
  | control before middle after inputs finalInputs event events beats
      noReset dataPhase allowed requests transition phase sameWorld rest ih =>
      intro sample member
      simp only [List.mem_cons] at member
      rcases member with head | tail
      · cases head
      · exact ih sample tail
  | response before after inputs finalInputs completed world beat events beats
      noReset dataPhase owner actualResponse cycle rest ih =>
      intro sample member
      simp only [List.mem_cons] at member
      rcases member with head | tail
      · cases head
      · exact ih sample tail

/-- With no actual response beats, the epoch cannot change devices/world
or the architectural CPU registers/flags/memory. NMI and arbitration control
state may still change through their explicitly observed events. -/
theorem empty_beats_preserve_cpu_and_world {World : Type}
    {platform : OperandBus.Platform World}
    {before after : ExecutionPhases.State World} {inputs finalInputs : Inputs}
    {events : List Event} {beats : List BusAccess.Beat}
    (steps : Steps platform before inputs events beats after finalInputs)
    (empty : beats = []) :
    after.world = before.world ∧ after.bus.machine.arch = before.bus.machine.arch := by
  revert empty
  induction steps with
  | refl state inputs noReset =>
      intro empty
      exact ⟨rfl, rfl⟩
  | sampled before after inputs nextInputs finalInputs events beats
      noReset nextNoReset dataPhase rest ih =>
      intro empty
      obtain ⟨worldFrame, cpuFrame⟩ := ih empty
      exact ⟨worldFrame.trans (sampleFrame_cpu_and_world before nextInputs).1,
        cpuFrame.trans (sampleFrame_cpu_and_world before nextInputs).2.1⟩
  | control before middle after inputs finalInputs event events beats
      noReset dataPhase allowed requests transition phase sameWorld rest ih =>
      intro empty
      obtain ⟨worldFrame, cpuFrame⟩ := ih empty
      exact ⟨worldFrame.trans sameWorld,
        cpuFrame.trans (BusControl.step_preserves_execution transition).1⟩
  | response before after inputs finalInputs completed world beat events beats
      noReset dataPhase owner actualResponse cycle rest ih =>
      intro empty
      simp at empty

end EpochInput
end SectorLisp.Intel8086

#print axioms SectorLisp.Intel8086.EpochInput.sampleFrame_cpu_and_world
#print axioms SectorLisp.Intel8086.EpochInput.sampleFrame_nmi
#print axioms SectorLisp.Intel8086.EpochInput.requests_use_current_inputs
#print axioms SectorLisp.Intel8086.EpochInput.steps_reset_low
#print axioms SectorLisp.Intel8086.EpochInput.steps_preserve_lock
#print axioms SectorLisp.Intel8086.EpochInput.data_lock_blocks_grant

#print axioms SectorLisp.Intel8086.EpochInput.trace_response_beats
#print axioms SectorLisp.Intel8086.EpochInput.sampled_inputs_reset_low

#print axioms SectorLisp.Intel8086.EpochInput.empty_beats_preserve_cpu_and_world
