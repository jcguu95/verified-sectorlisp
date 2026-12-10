import SectorLisp.Intel8086.RequestRunControl

namespace SectorLisp.Intel8086
namespace RequestResetControl

/-- Capture a decoded request observation once. This is retained metadata,
not a speculative CPU bus effect and not a replay of NMI/INTR sampling.
Configuration is captured at observation time; physical RQ/GT pulse decoding
and replay across an unspecified reset configuration remain OPEN. -/
structure Observation where
  configuration : Configuration
  inputs : Inputs

def remember (awaiting : Bool) (configuration : Configuration) (inputs : Inputs) : List Observation :=
  if awaiting then [⟨configuration, inputs⟩] else []

inductive Origin (World : Type) where
  | ordinary (before : RequestRunControl.Ordinary World)
  | repeating (before : RequestRunControl.Repeating World)
  | prefixSnapshot (before current : RequestEpochInput.State World)
      (events : List RequestEpochInput.Event) (beats : List BusAccess.Beat)
      (repeatContext : Option RepeatControl.Context)

/-- The abandoned origin is evidence/audit data only. Release never resumes
that REP/WAIT/data continuation. Current CPU/world is the actual held prefix;
deferred observations survive changes of the current RESET input sample. -/
structure Held (World : Type) where
  input : InputControl.State World
  origin : Origin World
  deferred : List Observation
  previous : input.previousReset = true
  mode : input.bus.machine.mode = .resetHeld

structure Released (World : Type) where
  input : InputControl.State World
  abandoned : Origin World
  deferred : List Observation
  awaiting : Bool

def holdOrdinary {World : Type} (before : RequestRunControl.Ordinary World)
    (inputs : Inputs) : Held World :=
  { input := InputControl.resetHeld before.input inputs
    origin := .ordinary before
    deferred := remember before.awaiting before.input.bus.machine.configuration before.input.inputs ++
      [⟨before.input.bus.machine.configuration, inputs⟩]
    previous := rfl
    mode := rfl }

def holdRepeating {World : Type} (before : RequestRunControl.Repeating World)
    (inputs : Inputs) : Held World :=
  let stopped := RepeatControl.resetStop before.core inputs
  let heldInput := InputControl.resetHeld (RepeatControl.asInput stopped) inputs
  { input := heldInput
    origin := .repeating before
    deferred := remember before.awaiting before.core.bus.machine.configuration before.core.inputs ++
      [⟨before.core.bus.machine.configuration, inputs⟩]
    previous := rfl
    mode := rfl }

def holdPrefix {World : Type} (before current : RequestEpochInput.State World)
    (events : List RequestEpochInput.Event) (beats : List BusAccess.Beat)
    (repeatContext : Option RepeatControl.Context) (inputs : Inputs) : Held World :=
  { input := InputControl.resetHeld (RequestEpochInput.asInput current) inputs
    origin := .prefixSnapshot before current events beats repeatContext
    deferred := remember current.awaiting current.frame.bus.machine.configuration current.inputs ++
      [⟨current.frame.bus.machine.configuration, inputs⟩]
    previous := rfl
    mode := rfl }

def keepHeld {World : Type} (before : Held World) (inputs : Inputs) : Held World :=
  { input := InputControl.resetHeld before.input inputs
    origin := before.origin
    deferred := before.deferred ++ [⟨before.input.bus.machine.configuration, inputs⟩]
    previous := rfl
    mode := rfl }

def release {World : Type} (before : Held World) (inputs : Inputs) (machine : Machine) : Released World :=
  { input := InputControl.resetReleased before.input inputs machine
    abandoned := before.origin
    deferred := before.deferred
    awaiting := true }

/-- Deferred observations cannot be silently dropped when returning to the
ordinary token-only dispatcher. A future real observation-to-latch/drain
relation must consume them; this readiness condition never gates RESET,
release, completion of an already-started cycle, or register-only EU work. -/
def CanExport {World : Type} (state : Released World) : Prop := state.deferred = []

inductive State (World : Type) where
  | source (origin : Origin World)
  | held (state : Held World)
  | released (state : Released World)

inductive Event where
  | held (inputs : Inputs)
  | released (inputs : Inputs)

inductive Step {World : Type} (platform : OperandBus.Platform World) :
    State World → Event → State World → Prop where
  | ordinary (before : RequestRunControl.Ordinary World) (inputs : Inputs)
      (high : inputs.reset = true) :
      Step platform (.source (.ordinary before)) (.held inputs) (.held (holdOrdinary before inputs))
  | repeating (before : RequestRunControl.Repeating World) (inputs : Inputs)
      (high : inputs.reset = true) :
      Step platform (.source (.repeating before)) (.held inputs) (.held (holdRepeating before inputs))
  | prefixSnapshot (before current : RequestEpochInput.State World)
      (events : List RequestEpochInput.Event) (beats : List BusAccess.Beat)
      (repeatContext : Option RepeatControl.Context) (inputs : Inputs)
      (actualPrefix : RequestEpochInput.Steps platform before events beats current)
      (high : inputs.reset = true) :
      Step platform (.source (.prefixSnapshot before current events beats repeatContext)) (.held inputs)
        (.held (holdPrefix before current events beats repeatContext inputs))
  | held (before : Held World) (inputs : Inputs) (high : inputs.reset = true) :
      Step platform (.held before) (.held inputs) (.held (keepHeld before inputs))
  | released (before : Held World) (inputs : Inputs) (machine : Machine)
      (low : inputs.reset = false) (completion : ResetCompletion before.input.bus.machine machine)
      (noInternal : machine.pending.internal = none) (noSingleStep : machine.pending.singleStep = false)
      (firstFetch : machine.prefetch.nextOffset = machine.arch.ip) :
      Step platform (.held before) (.released inputs) (.released (release before inputs machine))

theorem ordinary_reset_never_waits_for_pulse {World : Type} (platform : OperandBus.Platform World)
    (before : RequestRunControl.Ordinary World) (inputs : Inputs) (high : inputs.reset = true) :
    Step platform (.source (.ordinary before)) (.held inputs) (.held (holdOrdinary before inputs)) :=
  Step.ordinary before inputs high

theorem ordinary_hold_is_actual_input_reset {World : Type}
    (environment : InterruptLifecycle.Environment World) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (before : RequestRunControl.Ordinary World) (inputs : Inputs) (high : inputs.reset = true) :
    InputControl.Step environment profiles haltProfile waitProfile before.input .resetHeld
      (holdOrdinary before inputs).input := InputControl.Step.reset before.input inputs high

theorem repeating_hold_is_actual_reset_and_export {World : Type}
    (environment : InterruptLifecycle.Environment World) (profiles : ExecutionData.Profiles)
    (before : RequestRunControl.Repeating World) (inputs : Inputs) (high : inputs.reset = true) :
    RepeatControl.Step environment profiles before.core .resetStopped (RepeatControl.resetStop before.core inputs) ∧
    RepeatControl.Export (RepeatControl.resetStop before.core inputs) (holdRepeating before inputs).input :=
  ⟨RepeatControl.Step.reset before.core inputs high,
    RepeatControl.Export.resetStopped (RepeatControl.resetStop before.core inputs) rfl rfl high⟩

theorem prefix_hold_keeps_all_actual_effects {World : Type}
    (before current : RequestEpochInput.State World) (events : List RequestEpochInput.Event)
    (beats : List BusAccess.Beat) (repeatContext : Option RepeatControl.Context) (inputs : Inputs) :
    (holdPrefix before current events beats repeatContext inputs).input.world = current.frame.world ∧
    (holdPrefix before current events beats repeatContext inputs).input.bus.machine.arch = current.frame.bus.machine.arch ∧
    (holdPrefix before current events beats repeatContext inputs).origin =
      .prefixSnapshot before current events beats repeatContext := ⟨rfl, rfl, rfl⟩

theorem unconsumed_observation_is_retained {World : Type}
    (before : RequestRunControl.Ordinary World) (inputs : Inputs) (unconsumed : before.awaiting = true) :
    (holdOrdinary before inputs).deferred =
      [⟨before.input.bus.machine.configuration, before.input.inputs⟩,
       ⟨before.input.bus.machine.configuration, inputs⟩] := by
  simp [holdOrdinary, remember, unconsumed]

theorem consumed_observation_not_reissued {World : Type}
    (before : RequestRunControl.Ordinary World) (inputs : Inputs) (consumed : before.awaiting = false) :
    (holdOrdinary before inputs).deferred = [⟨before.input.bus.machine.configuration, inputs⟩] := by
  simp [holdOrdinary, remember, consumed]

/-- Actual fresh sample -> immediate RESET: the sampled request remains in
metadata even though the current input is replaced by RESET-high. -/
theorem actual_sample_then_reset_retains_observation {World : Type}
    (environment : InterruptLifecycle.Environment World) (profiles : ExecutionData.Profiles)
    (before : RequestRunControl.Ordinary World) (sampleInputs resetInputs : Inputs)
    (canOperate : InputControl.CanOperate before.input) (sampleLow : sampleInputs.reset = false)
    (consumed : before.awaiting = false) (resetHigh : resetInputs.reset = true) :
    let sampled := RequestObservation.sampled (RequestRunControl.ordinaryView before) sampleInputs
    let next := RequestRunControl.afterOrdinaryObservation before sampled
    RequestRunControl.Step environment profiles (.ordinary before) (.ordinaryObserved (.observed sampleInputs))
      (.ordinary next) ∧
    Step environment.platform (.source (.ordinary next)) (.held resetInputs) (.held (holdOrdinary next resetInputs)) ∧
    (holdOrdinary next resetInputs).deferred =
      [⟨before.input.bus.machine.configuration, sampleInputs⟩,
       ⟨before.input.bus.machine.configuration, resetInputs⟩] := by
  dsimp only []
  constructor
  · apply RequestRunControl.Step.ordinaryObserved
    · exact True.intro
    · exact canOperate
    · exact RequestObservation.Step.observed (RequestRunControl.ordinaryView before) sampleInputs
        canOperate.1 sampleLow consumed rfl
  · constructor
    · exact Step.ordinary _ resetInputs resetHigh
    · rfl

theorem held_release_is_actual_input_step {World : Type}
    (environment : InterruptLifecycle.Environment World) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (before : Held World) (inputs : Inputs) (machine : Machine) (low : inputs.reset = false)
    (completion : ResetCompletion before.input.bus.machine machine)
    (noInternal : machine.pending.internal = none) (noSingleStep : machine.pending.singleStep = false)
    (firstFetch : machine.prefetch.nextOffset = machine.arch.ip) :
    InputControl.Step environment profiles haltProfile waitProfile before.input .resetReleased
      (release before inputs machine).input :=
  InputControl.Step.release before.input inputs machine low before.previous before.mode completion
    noInternal noSingleStep firstFetch

theorem release_matches_existing_ResetWait {World : Type}
    (before : Held World) (inputs : Inputs) (machine : Machine)
    (completion : ResetCompletion before.input.bus.machine machine)
    (firstFetch : machine.prefetch.nextOffset = machine.arch.ip) :
    ResetWait.ResetStep ⟨before.input.bus.machine, before.input.previousReset⟩ false
      ⟨(release before inputs machine).input.bus.machine, (release before inputs machine).input.previousReset⟩ :=
  ResetWait.ResetStep.release _ machine before.previous before.mode completion firstFetch

theorem release_preserves_world_observations_and_abandoned_origin {World : Type}
    (before : Held World) (inputs : Inputs) (machine : Machine) :
    (release before inputs machine).input.world = before.input.world ∧
    (release before inputs machine).deferred = before.deferred ∧
    (release before inputs machine).abandoned = before.origin ∧
    (release before inputs machine).awaiting = true := ⟨rfl, rfl, rfl, rfl⟩

theorem release_init_is_nonunique_and_memory_preserving {World : Type}
    (before : Held World) (machine : Machine) (completion : ResetCompletion before.input.bus.machine machine) :
    ∃ registers, machine.arch = resetArchitectural before.input.bus.machine.arch.memory registers := completion.1

theorem release_has_documented_entry_and_flags {World : Type}
    (before : Held World) (machine : Machine) (completion : ResetCompletion before.input.bus.machine machine) :
    machine.arch.ip = 0 ∧ machine.arch.segments .cs = BitVec.ofNat 16 0xffff ∧
    machine.arch.flags = clearedFlags ∧ machine.arch.memory = before.input.bus.machine.arch.memory :=
  reset_postcondition completion.1

/- Still OPEN: actual drain of retained historical request observations into
maximum-mode pending state without replaying an already consumed pulse;
global export after that drain; reset configuration/pulse timing and device
reset effects; fetch/INTA/entry microclocks. CanExport is not a drain proof.
No relation resumes abandoned REP/WAIT/partial writes. Memory/World stays the
actual prefix snapshot; arbitrary post-reset general registers are allowed
by ResetCompletion, not invented zeros. Internal/singleStep discard follows
existing InputControl refinement, not a claim of complete bitwise reset data. -/

end RequestResetControl
end SectorLisp.Intel8086

#print axioms SectorLisp.Intel8086.RequestResetControl.ordinary_reset_never_waits_for_pulse
#print axioms SectorLisp.Intel8086.RequestResetControl.ordinary_hold_is_actual_input_reset
#print axioms SectorLisp.Intel8086.RequestResetControl.repeating_hold_is_actual_reset_and_export
#print axioms SectorLisp.Intel8086.RequestResetControl.prefix_hold_keeps_all_actual_effects
#print axioms SectorLisp.Intel8086.RequestResetControl.unconsumed_observation_is_retained
#print axioms SectorLisp.Intel8086.RequestResetControl.consumed_observation_not_reissued
#print axioms SectorLisp.Intel8086.RequestResetControl.actual_sample_then_reset_retains_observation
#print axioms SectorLisp.Intel8086.RequestResetControl.held_release_is_actual_input_step
#print axioms SectorLisp.Intel8086.RequestResetControl.release_matches_existing_ResetWait
#print axioms SectorLisp.Intel8086.RequestResetControl.release_preserves_world_observations_and_abandoned_origin
#print axioms SectorLisp.Intel8086.RequestResetControl.release_init_is_nonunique_and_memory_preserving
#print axioms SectorLisp.Intel8086.RequestResetControl.release_has_documented_entry_and_flags
