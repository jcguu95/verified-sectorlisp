import SectorLisp.Intel8086.InputControl
import SectorLisp.Intel8086.RepeatRestart
import SectorLisp.Intel8086.StringBus
import SectorLisp.Intel8086.EpochInput

namespace SectorLisp.Intel8086
namespace RepeatControl

/-- Intel1979 2-24,2-41..43. This controller retains the actual consumed
prefixes, independently of the queue's later contents. It never rewrites code
on interrupt return. Repeated prefix classes retain unresolved source status. -/
structure Context where
  original : Machine
  raw : RawPrefixes
  length : Nat
  operation : StringOperation
  width : Width
  repeatKind : RepeatKind

inductive Phase (World : Type) where
  | iteration
  | primitiveBoundary (continues : Bool)
  | interrupt (phase : InterruptLifecycle.Phase World)
  | completed
  | abandoned

structure State (World : Type) where
  bus : BusControl.State
  world : World
  inputs : Inputs
  context : Context
  phase : Phase World

def repeatKind : RawPrefixes → Option RepeatKind
  | [] => none
  | .repeat kind :: _ => some kind
  | _ :: rest => repeatKind rest

def start {World : Type} (before : BusControl.State) (world : World) (inputs : Inputs)
    (raw : RawPrefixes) (length : Nat) (operation : StringOperation)
    (width : Width) (kind : RepeatKind) : State World :=
  { bus := { before with machine := ExecutionData.beginInstruction before.machine raw }
    world := world
    inputs := inputs
    context := ⟨before.machine, raw, length, operation, width, kind⟩
    phase := .iteration }

def selected {World : Type} (state : State World) : Option Segment :=
  ExecutionData.selectedSegment state.context.raw

/-- The same actual bus epoch realizes all reads/writes of one iteration.
No register/flag state is guessed from the source instruction or a desired
loop endpoint. LOCK remains active across primitive boundaries. -/
def afterPrimitive {World : Type} (state : State World) (bus : BusControl.State)
    (arch : ArchitecturalState) (world : World) (inputs : Inputs)
    (continues : Bool) : State World :=
  { state with
    bus := { bus with machine := { bus.machine with arch := arch } }
    world := world
    inputs := inputs
    phase := .primitiveBoundary continues }

def finish {World : Type} (profiles : ExecutionData.Profiles) (state : State World) : State World :=
  let instruction : Instruction := .string state.context.operation state.context.width
  let advanced : Machine :=
    { state.bus.machine with
      arch := SectorLisp.X86.setIp state.bus.machine.arch
        (state.context.original.arch.ip + BitVec.ofNat 16 state.context.length) }
  let machine := Retirement.finishData instruction state.context.original advanced
    .completed profiles.trapSampling
  { state with bus := { state.bus with machine := machine }, phase := .completed }

def toLifecycle {World : Type} (state : State World)
    (phase : InterruptLifecycle.Phase World) : InterruptLifecycle.State World :=
  { machine := state.bus.machine, world := state.world, inputs := state.inputs, phase := phase }

def fromLifecycle {World : Type} (state : State World)
    (after : InterruptLifecycle.State World) : State World :=
  { state with
    bus := { state.bus with
      machine := after.machine
      acknowledge := match after.phase with
        | .acknowledgeFirst _ => some .first
        | .acknowledgeSecond _ => some .second
        | _ => none }
    world := after.world
    inputs := after.inputs
    phase := .interrupt after.phase }

/-- A pending maskable request uses the same derived saved IP as NMI, but
only the actual second INTA device response supplies its interrupt vector.
The extra original prefixes disappear from subsequent execution by restoring
the last prefix's address, never by editing memory. -/
def acknowledgeRestart {World : Type} (state : State World) (offset : Word) :
    InterruptLifecycle.State World :=
  { (toLifecycle state .boundary) with
    machine := { state.bus.machine with arch := SectorLisp.X86.setIp state.bus.machine.arch offset } }

def sample {World : Type} (before : State World) (inputs : Inputs) : State World :=
  let pending : PendingInterrupts :=
    { before.bus.machine.pending with
      nmi := InterruptControl.latchNmi before.bus.machine.previousNmiLevel
        inputs.nmi before.bus.machine.pending.nmi }
  let machine : Machine :=
    { before.bus.machine with pending := pending, previousNmiLevel := inputs.nmi }
  { before with bus := { before.bus with machine := machine }, inputs := inputs }

def resetStop {World : Type} (before : State World) (inputs : Inputs) : State World :=
  { before with
    bus := { before.bus with
      machine := { before.bus.machine with mode := .resetHeld }
      cycleActive := false
      acknowledge := none }
    inputs := inputs
    phase := .abandoned }

/-- Only actual arbitration may be interleaved here. CPU-cycle and INTA
progress require their device responses and cannot be fabricated as empty
control steps. Intel1979 2-18,2-24: LOCK and both INTA phases gate grants. -/
def arbitrationEvent : BusControl.Event → Bool
  | .requests _ _ | .grantDma | .grantRequest0 | .grantRequest1
    | .releaseDma | .releaseRequest0 | .releaseRequest1 => true
  | _ => false

inductive Event where
  | sampled (inputs : Inputs)
  | resetStopped
  | arbitration (event : BusControl.Event)
  | started (fetch : List PrefetchBus.Event)
  | primitive (events : List EpochInput.Event) (beats : List BusAccess.Beat)
      (finalInputs : Inputs)
  | resumed | completed
  | entered (cause : InterruptControl.Cause)
  | acknowledgeStarted
  | interrupt (event : InterruptLifecycle.Event)

inductive Start {World : Type} (platform : OperandBus.Platform World) :
    BusControl.State → World → Inputs → List PrefetchBus.Event → State World → Prop where
  | parsed (before consumed : Machine) (world readWorld : World) (inputs : Inputs)
      (parsed : ExecutionData.Parsed platform before consumed world readWorld)
      (bus : BusControl.State) (operation : StringOperation) (width : Width) (kind : RepeatKind)
      (original : before.mode = .running) (noReset : inputs.reset = false)
      (coherent : bus.machine = consumed) (idle : bus.cycleActive = false)
      (noAcknowledge : bus.acknowledge = none)
      (instruction : parsed.decoded.instruction = .string operation width)
      (repeatPrefix : repeatKind parsed.decoded.rawPrefixes = some kind)
      (distinct : assessPrefixes parsed.decoded.rawPrefixes ≠ .repeatedClass)
      (decision : InterruptControl.chooseBoundary before.arch.flags
        before.pending before.recognition inputs.intr = .executeNext) :
      Start platform { bus with machine := before } world inputs parsed.events
        (start bus readWorld inputs parsed.decoded.rawPrefixes parsed.decoded.length operation width kind)

inductive Step {World : Type} (environment : InterruptLifecycle.Environment World)
    (profiles : ExecutionData.Profiles) : State World → Event → State World → Prop where
  | reset (before : State World) (inputs : Inputs) (high : inputs.reset = true) :
      Step environment profiles before .resetStopped (resetStop before inputs)
  | sampled (before : State World) (inputs : Inputs)
      (beforeLow : before.inputs.reset = false) (afterLow : inputs.reset = false)
      (active : before.bus.machine.mode = .running) :
      Step environment profiles before (.sampled inputs) (sample before inputs)
  | arbitration (before : State World) (event : BusControl.Event)
      (after : BusControl.State) (noReset : before.inputs.reset = false)
      (active : before.bus.machine.mode = .running)
      (allowed : arbitrationEvent event = true)
      (requests : EpochInput.RequestsMatch before.inputs event)
      (execution : BusControl.Step before.bus before.inputs.hold event after none) :
      Step environment profiles before (.arbitration event) { before with bus := after }
  | primitive (before : State World) (after : ExecutionPhases.State World)
      (arch : ArchitecturalState) (events : List EpochInput.Event)
      (beats : List BusAccess.Beat) (finalInputs : Inputs) (continues : Bool)
      (phase : before.phase = .iteration) (noReset : before.inputs.reset = false)
      (history : EpochInput.Steps environment.platform
        ⟨.data, before.bus, before.world⟩ before.inputs events beats after finalInputs)
      (idle : after.bus.cycleActive = false) (noAcknowledge : after.bus.acknowledge = none)
      (body : StringBus.RepeatStep environment.platform (selected before)
        before.context.repeatKind before.context.operation before.context.width
        before.bus.machine.arch before.world beats arch after.world continues) :
      Step environment profiles before (.primitive events beats finalInputs)
        (afterPrimitive before after.bus arch after.world finalInputs continues)
  | resume (before : State World) (phase : before.phase = .primitiveBoundary true)
      (noReset : before.inputs.reset = false)
      (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags
        before.bus.machine.pending before.bus.machine.recognition before.inputs.intr = .executeNext) :
      Step environment profiles before .resumed { before with phase := .iteration }
  | complete (before : State World) (phase : before.phase = .primitiveBoundary false)
      (noReset : before.inputs.reset = false) :
      Step environment profiles before .completed (finish profiles before)
  | enter (before : State World) (cause : InterruptControl.Cause) (offset : Word)
      (phase : before.phase = .primitiveBoundary true) (noReset : before.inputs.reset = false)
      (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags
        before.bus.machine.pending before.bus.machine.recognition before.inputs.intr = .enter cause)
      (saved : RepeatRestart.savedOffset before.context.original.arch.ip before.context.raw = .ok offset) :
      Step environment profiles before (.entered cause)
        (fromLifecycle before (InterruptLifecycle.beginCause (toLifecycle before .boundary) cause offset))
  | acknowledge (before : State World) (offset : Word)
      (phase : before.phase = .primitiveBoundary true) (noReset : before.inputs.reset = false)
      (owner : before.bus.machine.busOwner = .cpu)
      (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags
        before.bus.machine.pending before.bus.machine.recognition before.inputs.intr = .acknowledge)
      (saved : RepeatRestart.savedOffset before.context.original.arch.ip before.context.raw = .ok offset) :
      Step environment profiles before .acknowledgeStarted
        (fromLifecycle before (InterruptLifecycle.beginAcknowledge (acknowledgeRestart before offset)))
  | interrupt (before : State World) (phase : InterruptLifecycle.Phase World)
      (event : InterruptLifecycle.Event) (after : InterruptLifecycle.State World)
      (current : before.phase = .interrupt phase) (noReset : before.inputs.reset = false)
      (notSampled : event ≠ .sampled)
      (body : InterruptLifecycle.Step environment (toLifecycle before phase) event after) :
      Step environment profiles before (.interrupt event) (fromLifecycle before after)

/-- Only actual completed repetition or an actual ready handler can leave
this controller for ordinary instruction execution. IRET is then handled by
the existing InputControl/ExecutionPhases path; its queue flush causes a new
parse at the saved prefix address. An unfinished REP is never exported as a
completed identity instruction. -/
def asInput {World : Type} (state : State World) : InputControl.State World :=
  { bus := state.bus, world := state.world, inputs := state.inputs
    previousReset := false, phase := .boundary }

inductive Export {World : Type} : State World → InputControl.State World → Prop where
  | completed (state : State World) (phase : state.phase = .completed)
      (noReset : state.inputs.reset = false) : Export state (asInput state)
  | handler (state : State World) (phase : state.phase = .interrupt .ready)
      (noReset : state.inputs.reset = false) : Export state (asInput state)
  | resetStopped (state : State World) (phase : state.phase = .abandoned)
      (held : state.bus.machine.mode = .resetHeld) (high : state.inputs.reset = true) :
      Export state (InputControl.resetHeld (asInput state) state.inputs)

/-- A primitive does not release LOCK or replace the original parse context.
The concrete input controller samples NMI/INTR between primitive boundaries;
actual primitive epochs expose all input/control/response events. RESET
interruption inside an unfinished primitive remains a separate open relation. -/
theorem primitive_preserves_context {World : Type} (before : State World)
    (bus : BusControl.State) (arch : ArchitecturalState) (world : World)
    (inputs : Inputs) (continues : Bool) :
    (afterPrimitive before bus arch world inputs continues).context = before.context := rfl

theorem finish_uses_original_decoded_next_ip {World : Type}
    (profiles : ExecutionData.Profiles) (before : State World) :
    (finish profiles before).bus.machine.arch.ip =
      before.context.original.arch.ip + BitVec.ofNat 16 before.context.length := rfl

theorem finish_releases_lock {World : Type} (profiles : ExecutionData.Profiles)
    (before : State World) : (finish profiles before).bus.machine.locked = false := rfl

theorem primitive_lock {World : Type} {environment : InterruptLifecycle.Environment World}
    (before : State World) (after : ExecutionPhases.State World)
    (events : List EpochInput.Event) (beats : List BusAccess.Beat)
    (finalInputs : Inputs) (arch : ArchitecturalState) (continues : Bool)
    (history : EpochInput.Steps environment.platform
      ⟨.data, before.bus, before.world⟩ before.inputs events beats after finalInputs) :
    (afterPrimitive before after.bus arch after.world finalInputs continues).bus.machine.locked =
      before.bus.machine.locked := by
  exact EpochInput.steps_preserve_lock history

theorem export_preserves_actual_arch_and_world {World : Type}
    {before : State World} {after : InputControl.State World} (exported : Export before after) :
    after.world = before.world ∧ after.bus.machine.arch = before.bus.machine.arch := by
  cases exported <;> exact ⟨rfl, rfl⟩

theorem initial_zero_count_skips_all_memory {World : Type}
    {platform : OperandBus.Platform World} {selected : Option Segment}
    {kind : RepeatKind} {operation : StringOperation} {width : Width}
    {before after : ArchitecturalState} {world finalWorld : World}
    {beats : List BusAccess.Beat} {continues : Bool}
    (body : StringBus.RepeatStep platform selected kind operation width
      before world beats after finalWorld continues) (empty : before.regs .cx = 0) :
    beats = [] ∧ after = before ∧ finalWorld = world ∧ continues = false := by
  cases body with
  | zero world empty supported => exact ⟨rfl, rfl, rfl, rfl⟩
  | iteration iterated world after beats continues nonempty body decision =>
      exact False.elim (nonempty empty)


/-- The acknowledge interlock survives every lifecycle transition, including
minimum mode where the external LOCK signal is not asserted. -/
theorem lifecycle_first_acknowledge_interlock {World : Type}
    (before : State World) (after : InterruptLifecycle.State World) (offset : Word)
    (phase : after.phase = .acknowledgeFirst offset) :
    (fromLifecycle before after).bus.acknowledge = some .first := by
  simp [fromLifecycle, phase]

theorem lifecycle_second_acknowledge_interlock {World : Type}
    (before : State World) (after : InterruptLifecycle.State World) (offset : Word)
    (phase : after.phase = .acknowledgeSecond offset) :
    (fromLifecycle before after).bus.acknowledge = some .second := by
  simp [fromLifecycle, phase]

theorem arbitration_preserves_arch_and_world {World : Type}
    {environment : InterruptLifecycle.Environment World} {profiles : ExecutionData.Profiles}
    {before after : State World} {event : BusControl.Event}
    (step : Step environment profiles before (.arbitration event) after) :
    after.world = before.world ∧ after.bus.machine.arch = before.bus.machine.arch := by
  cases step with
  | arbitration event after noReset active allowed requests execution =>
      exact ⟨rfl, (BusControl.step_preserves_execution execution).1⟩


/-- RESET returns to the existing reset controller with its actual held-state
marker. Only ResetCompletion can resume execution after the pin is released. -/
theorem reset_export_has_held_marker {World : Type} (state : State World) :
    (InputControl.resetHeld (asInput state) state.inputs).previousReset = true ∧
    (InputControl.resetHeld (asInput state) state.inputs).bus.machine.mode = .resetHeld :=
  ⟨rfl, rfl⟩


/-- The final observed sample becomes the actual next-boundary input state;
it is not replaced by the incoming sample or a caller-selected hidden input. -/
theorem primitive_keeps_final_inputs {World : Type} (before : State World)
    (bus : BusControl.State) (arch : ArchitecturalState) (world : World)
    (finalInputs : Inputs) (continues : Bool) :
    (afterPrimitive before bus arch world finalInputs continues).inputs = finalInputs := rfl

theorem primitive_trace_has_actual_beats {World : Type}
    {platform : OperandBus.Platform World} {before after : ExecutionPhases.State World}
    {inputs finalInputs : Inputs} {events : List EpochInput.Event} {beats : List BusAccess.Beat}
    (history : EpochInput.Steps platform before inputs events beats after finalInputs) :
    EpochInput.responseBeats events = beats := EpochInput.trace_response_beats history

theorem primitive_final_inputs_reset_low {World : Type}
    {platform : OperandBus.Platform World} {before after : ExecutionPhases.State World}
    {inputs finalInputs : Inputs} {events : List EpochInput.Event} {beats : List BusAccess.Beat}
    (history : EpochInput.Steps platform before inputs events beats after finalInputs) :
    finalInputs.reset = false := (EpochInput.steps_reset_low history).2

end RepeatControl
end SectorLisp.Intel8086

#print axioms SectorLisp.Intel8086.RepeatControl.primitive_preserves_context
#print axioms SectorLisp.Intel8086.RepeatControl.finish_uses_original_decoded_next_ip
#print axioms SectorLisp.Intel8086.RepeatControl.finish_releases_lock
#print axioms SectorLisp.Intel8086.RepeatControl.primitive_lock

#print axioms SectorLisp.Intel8086.RepeatControl.export_preserves_actual_arch_and_world

#print axioms SectorLisp.Intel8086.RepeatControl.initial_zero_count_skips_all_memory

#print axioms SectorLisp.Intel8086.RepeatControl.lifecycle_first_acknowledge_interlock
#print axioms SectorLisp.Intel8086.RepeatControl.lifecycle_second_acknowledge_interlock
#print axioms SectorLisp.Intel8086.RepeatControl.arbitration_preserves_arch_and_world

#print axioms SectorLisp.Intel8086.RepeatControl.reset_export_has_held_marker

#print axioms SectorLisp.Intel8086.RepeatControl.primitive_keeps_final_inputs
#print axioms SectorLisp.Intel8086.RepeatControl.primitive_trace_has_actual_beats
#print axioms SectorLisp.Intel8086.RepeatControl.primitive_final_inputs_reset_low
