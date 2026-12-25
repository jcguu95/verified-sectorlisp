import SectorLisp.Intel8086.ResetWait
import SectorLisp.Intel8086.ExecutionPhases
import SectorLisp.Intel8086.InterruptLifecycle
import SectorLisp.Intel8086.EpochInput

namespace SectorLisp.Intel8086
namespace InputControl

/-- Printed2-18,2-24,2-29..30. HALT's external-interrupt wording does not
resolve the simultaneous TF case. The source choice is explicit; the default
must not be inferred to be modern silicon behavior. -/
inductive HaltTrapProfile where
  | externalOnly | ordinaryTrapPriority
  deriving DecidableEq, Repr

/-- The selected pages permit an interrupt after a WAIT test but do not
explicitly specify WAIT's saved-IP rule. These two concrete offsets are
named source readings; no arbitrary supplied return address is accepted.
An active TEST has already completed WAIT and always uses the next IP. -/
inductive WaitResumeProfile where
  | retryWaitStart | nextInstruction
  deriving DecidableEq, Repr

inductive Phase (World : Type) where
  | boundary
  | waiting (nextIP : Word) (clocksUntilTest : Nat)
  | waitBoundary (nextIP : Word) (ready : Bool)
  | interrupt (phase : InterruptLifecycle.Phase World)

structure State (World : Type) where
  bus : BusControl.State
  world : World
  inputs : Inputs
  previousReset : Bool
  phase : Phase World

def CanOperate {World : Type} (state : State World) : Prop :=
  state.inputs.reset = false ∧ state.previousReset = false ∧
  state.bus.machine.mode ≠ .resetHeld

def resetHeld {World : Type} (state : State World) (inputs : Inputs) : State World :=
  { state with
    bus := { state.bus with
      machine := { state.bus.machine with mode := .resetHeld }
      cycleActive := false
      acknowledge := none }
    inputs := inputs
    previousReset := true
    phase := .boundary }

/-- Holding RESET abandons the active controller continuation without any
memory/I/O response. Undocumented pending/control values are not set to zero.
External-world effects of a reset pin on devices belong to the environment. -/
def resetReleased {World : Type} (state : State World) (inputs : Inputs)
    (machine : Machine) : State World :=
  { state with
    bus := { state.bus with machine := machine }
    inputs := inputs
    previousReset := false
    phase := .boundary }

def sampled {World : Type} (state : State World) (inputs : Inputs) : State World :=
  let machine : Machine :=
    { state.bus.machine with
      pending := { state.bus.machine.pending with
        nmi := InterruptControl.latchNmi state.bus.machine.previousNmiLevel
          inputs.nmi state.bus.machine.pending.nmi }
      previousNmiLevel := inputs.nmi }
  { state with inputs := inputs, bus := { state.bus with machine := machine } }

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
    phase := match after.phase with
      | .ready => .boundary
      | other => .interrupt other }

def asWait {World : Type} (state : State World) (nextIP : Word)
    (clocksUntilTest : Nat) : ResetWait.WaitFrame :=
  ⟨state.bus.machine, nextIP, clocksUntilTest⟩

def fromWait {World : Type} (state : State World) (frame : ResetWait.WaitFrame)
    (finished : Bool) : State World :=
  { state with
    bus := { state.bus with machine := frame.machine }
    phase := if finished then .boundary else .waiting frame.nextIP frame.clocksUntilTest }

/-- HALT wakes for recognized external requests. General-register/flag
changes are performed by actual interrupt entry, never by a guessed handler.
The ordinaryTrapPriority variant records the unresolved TF/HLT reading. -/
def haltDecision (profile : HaltTrapProfile) (machine : Machine) (intr : Bool) :
    InterruptControl.BoundaryDecision :=
  let singleStep := match profile with
    | .externalOnly => false
    | .ordinaryTrapPriority => machine.pending.singleStep
  let pending : PendingInterrupts :=
    { machine.pending with internal := none, singleStep := singleStep }
  InterruptControl.chooseBoundary machine.arch.flags pending machine.recognition intr

def wakeMachine (machine : Machine) : Machine := { machine with mode := .running }

def waitRecognitionMachine (profile : WaitResumeProfile) (machine : Machine)
    (nextIP : Word) (testReady : Bool) : Machine :=
  let offset := if testReady then nextIP else match profile with
    | .retryWaitStart => machine.arch.ip
    | .nextInstruction => nextIP
  { machine with mode := .running, arch := SectorLisp.X86.setIp machine.arch offset }

/-- Only the seven external arbitration events are controller interleavings.
Device cycles and INTA responses cannot be manufactured as empty events. -/
def arbitrationEvent : BusControl.Event → Bool
  | .requests _ _ | .grantDma | .grantRequest0 | .grantRequest1
    | .releaseDma | .releaseRequest0 | .releaseRequest1 => true
  | _ => false

/-- The actual pre-instruction bus state is an input, not an existentially
chosen set of pending requests. Decoding changes the consumed CPU/queue/RAM
projection, while preserving the original arbitration fields for the epoch.
Actual epoch input/control/response events and finalInputs are returned to
the dispatcher; unfinished-epoch RESET abort and clock refinement remain open. -/
inductive InstructionEpoch {World : Type} (platform : OperandBus.Platform World)
    (profiles : ExecutionData.Profiles) :
    BusControl.State → World → Inputs → List PrefetchBus.Event → List EpochInput.Event →
      List BusAccess.Beat → ExecutionPhases.State World → Inputs → Prop where
  | execute (original : BusControl.State) (consumed : Machine) (world readWorld : World)
      (inputs finalInputs : Inputs) (events : List EpochInput.Event)
      (parsed : ExecutionData.Parsed platform original.machine consumed world readWorld)
      (idle : original.cycleActive = false) (noAcknowledge : original.acknowledge = none)
      (selected : Option Segment) (beats : List BusAccess.Beat)
      (dataEnd : ExecutionPhases.State World) (actualArch : ArchitecturalState)
      (context : ExecutionData.completedContext parsed.decoded.rawPrefixes = .ok selected)
      (history : EpochInput.Steps platform
        (ExecutionPhases.begin { original with machine := consumed } readWorld parsed.decoded.rawPrefixes)
        inputs events beats dataEnd finalInputs)
      (action : ExecutionData.Action platform profiles selected parsed.decoded.length
        parsed.decoded.instruction consumed.arch readWorld beats actualArch dataEnd.world) :
      InstructionEpoch platform profiles original world inputs parsed.events events beats
        (ExecutionPhases.retire profiles parsed.decoded.instruction original.machine dataEnd actualArch)
        finalInputs


/-- Retirement saves the epoch's actual final input sample alongside its bus
and device state. The next boundary never reuses a stale incoming sample. -/
def afterInstruction {World : Type} (before : State World)
    (after : ExecutionPhases.State World) (finalInputs : Inputs) : State World :=
  { before with bus := after.bus, world := after.world, inputs := finalInputs }

inductive Event where
  | resetHeld | resetReleased
  | inputsSampled (inputs : Inputs)
  | instruction (fetch : List PrefetchBus.Event) (events : List EpochInput.Event)
      (beats : List BusAccess.Beat) (finalInputs : Inputs)
  | waitStarted | waitClock | waitTested (ready : Bool) | waitContinued
  | interrupt (event : InterruptLifecycle.Event)
  | haltWake | arbitration (event : BusControl.Event)

/-- A real composition of the existing instruction epoch, RESET, WAIT and
interrupt entry relations. RESET gates every constructor, including an
in-progress interrupt entry and WAIT. Clock-level refinement inside a whole
instruction epoch and EU/BIU overlap remain separate obligations. -/
inductive Step {World : Type} (environment : InterruptLifecycle.Environment World)
    (profiles : ExecutionData.Profiles) (haltProfile : HaltTrapProfile)
    (waitProfile : WaitResumeProfile) :
    State World → Event → State World → Prop where
  | reset (state : State World) (inputs : Inputs) (high : inputs.reset = true) :
      Step environment profiles haltProfile waitProfile state .resetHeld (resetHeld state inputs)
  /-- Intel1979 2-29 "terminates all activities": discard the old CPU
  internal-interrupt and single-step continuation at reset release. These are
  refinement constraints, not claims that the manual supplies a bitwise reset
  table for every control field. NMI, its old level, recognition windows,
  request latches and LOCK retain their existing unspecified reset status. -/
  | release (state : State World) (inputs : Inputs) (machine : Machine)
      (low : inputs.reset = false) (held : state.previousReset = true)
      (mode : state.bus.machine.mode = .resetHeld)
      (completion : ResetCompletion state.bus.machine machine)
      (noInternal : machine.pending.internal = none)
      (noSingleStep : machine.pending.singleStep = false)
      (firstFetch : machine.prefetch.nextOffset = machine.arch.ip) :
      Step environment profiles haltProfile waitProfile state .resetReleased
        (resetReleased state inputs machine)
  | sample (state : State World) (inputs : Inputs)
      (canOperate : CanOperate state) (low : inputs.reset = false) :
      Step environment profiles haltProfile waitProfile state (.inputsSampled inputs) (sampled state inputs)
  | instruction (state : State World) (fetch : List PrefetchBus.Event)
      (events : List EpochInput.Event) (beats : List BusAccess.Beat)
      (after : ExecutionPhases.State World) (finalInputs : Inputs)
      (canOperate : CanOperate state) (phase : state.phase = .boundary)
      (running : state.bus.machine.mode = .running)
      (decision : InterruptControl.chooseBoundary state.bus.machine.arch.flags
        state.bus.machine.pending state.bus.machine.recognition state.inputs.intr = .executeNext)
      (execution : InstructionEpoch environment.platform profiles
        state.bus state.world state.inputs fetch events beats after finalInputs) :
      Step environment profiles haltProfile waitProfile state (.instruction fetch events beats finalInputs)
        (afterInstruction state after finalInputs)
  | waitStarted (state : State World) (consumed : Machine) (readWorld : World)
      (parsed : ExecutionData.Parsed environment.platform
        state.bus.machine consumed state.world readWorld)
      (canOperate : CanOperate state) (phase : state.phase = .boundary)
      (running : state.bus.machine.mode = .running)
      (decision : InterruptControl.chooseBoundary state.bus.machine.arch.flags
        state.bus.machine.pending state.bus.machine.recognition state.inputs.intr = .executeNext)
      (waitInstruction : parsed.decoded.instruction = .wait)
      (selected : Option Segment)
      (context : ExecutionData.completedContext parsed.decoded.rawPrefixes = .ok selected) :
      Step environment profiles haltProfile waitProfile state .waitStarted
        { (fromWait { state with world := readWorld }
          (if state.inputs.testReady then
            ResetWait.waitReady (ResetWait.beginWait
              (ExecutionData.beginInstruction consumed parsed.decoded.rawPrefixes) parsed.decoded.length)
          else ResetWait.beginWait
            (ExecutionData.beginInstruction consumed parsed.decoded.rawPrefixes) parsed.decoded.length)
          state.inputs.testReady) with
          phase := .waitBoundary (consumed.arch.ip + BitVec.ofNat 16 parsed.decoded.length)
            state.inputs.testReady }
  | waitClock (state : State World) (nextIP : Word) (count : Nat)
      (canOperate : CanOperate state) (phase : state.phase = .waiting nextIP count)
      (waiting : state.bus.machine.mode = .waiting) (notDue : 1 < count) :
      Step environment profiles haltProfile waitProfile state .waitClock
        (fromWait state (ResetWait.waitTick (asWait state nextIP count)) false)
  | waitTest (state : State World) (nextIP : Word) (count : Nat)
      (canOperate : CanOperate state) (phase : state.phase = .waiting nextIP count)
      (waiting : state.bus.machine.mode = .waiting) (due : count = 1)
      :
      Step environment profiles haltProfile waitProfile state (.waitTested state.inputs.testReady)
        { (fromWait state
          (if state.inputs.testReady then ResetWait.waitReady (asWait state nextIP count)
          else ResetWait.waitAgain (asWait state nextIP count)) state.inputs.testReady) with
          phase := .waitBoundary nextIP state.inputs.testReady }
  | waitContinue (state : State World) (nextIP : Word) (testReady : Bool)
      (canOperate : CanOperate state) (phase : state.phase = .waitBoundary nextIP testReady)
      (decision : InterruptControl.chooseBoundary state.bus.machine.arch.flags
        state.bus.machine.pending state.bus.machine.recognition state.inputs.intr = .executeNext) :
      Step environment profiles haltProfile waitProfile state .waitContinued
        { state with
          bus := { state.bus with machine :=
            if testReady then
              Retirement.finishData .wait state.bus.machine state.bus.machine .completed profiles.trapSampling
            else state.bus.machine }
          phase := if testReady then .boundary else .waiting nextIP 5 }
  | waitInterrupted (state : State World) (nextIP : Word) (testReady : Bool)
      (canOperate : CanOperate state) (phase : state.phase = .waitBoundary nextIP testReady)
      (event : InterruptLifecycle.Event) (after : InterruptLifecycle.State World)
      (execution : InterruptLifecycle.Step environment
        { (toLifecycle state .boundary) with
          machine := waitRecognitionMachine waitProfile state.bus.machine nextIP testReady } event after)
      (interruptOnly : event ≠ .handlerReady) (notSampled : event ≠ .sampled) :
      Step environment profiles haltProfile waitProfile state (.interrupt event) (fromLifecycle state after)
  | interruptBoundary (state : State World) (event : InterruptLifecycle.Event)
      (after : InterruptLifecycle.State World)
      (canOperate : CanOperate state) (phase : state.phase = .boundary)
      (execution : InterruptLifecycle.Step environment (toLifecycle state .boundary) event after)
      (notSampled : event ≠ .sampled) :
      Step environment profiles haltProfile waitProfile state (.interrupt event) (fromLifecycle state after)
  | interruptProgress (state : State World) (phase : InterruptLifecycle.Phase World)
      (event : InterruptLifecycle.Event) (after : InterruptLifecycle.State World)
      (canOperate : CanOperate state) (current : state.phase = .interrupt phase)
      (execution : InterruptLifecycle.Step environment (toLifecycle state phase) event after)
      (notSampled : event ≠ .sampled) :
      Step environment profiles haltProfile waitProfile state (.interrupt event) (fromLifecycle state after)
  | haltWake (state : State World) (canOperate : CanOperate state)
      (phase : state.phase = .boundary) (halted : state.bus.machine.mode = .halted)
      (request : haltDecision haltProfile state.bus.machine state.inputs.intr ≠ .executeNext) :
      Step environment profiles haltProfile waitProfile state .haltWake
        { state with bus := { state.bus with machine := wakeMachine state.bus.machine } }
  | arbitration (state : State World) (event : BusControl.Event) (after : BusControl.State)
      (canOperate : CanOperate state) (actualArbitration : arbitrationEvent event = true)
      (requests : EpochInput.RequestsMatch state.inputs event)
      (execution : BusControl.Step state.bus state.inputs.hold event after none) :
      Step environment profiles haltProfile waitProfile state (.arbitration event)
        { state with bus := after }

theorem reset_blocks_operation {World : Type} (state : State World) (inputs : Inputs)
    (high : inputs.reset = true) : ¬CanOperate (resetHeld state inputs) := by
  simp [CanOperate, resetHeld, high]

theorem reset_hold_no_device_effect {World : Type} (state : State World) (inputs : Inputs) :
    (resetHeld state inputs).world = state.world ∧
    (resetHeld state inputs).bus.machine.arch = state.bus.machine.arch := ⟨rfl, rfl⟩

theorem sample_preserves_world {World : Type} (state : State World) (inputs : Inputs) :
    (sampled state inputs).world = state.world := rfl

theorem halt_wake_preserves_arch (machine : Machine) :
    (wakeMachine machine).arch = machine.arch := rfl

theorem reset_priority {World : Type} {environment : InterruptLifecycle.Environment World}
    {profiles : ExecutionData.Profiles} {haltProfile : HaltTrapProfile}
    {waitProfile : WaitResumeProfile} {before after : State World} {event : Event}
    (execution : Step environment profiles haltProfile waitProfile before event after)
    (high : before.inputs.reset = true) :
    event = .resetHeld ∨ event = .resetReleased := by
  cases execution <;> simp_all [CanOperate]

theorem wait_clock_preserves_arch_and_world {World : Type}
    {environment : InterruptLifecycle.Environment World} {profiles : ExecutionData.Profiles}
    {haltProfile : HaltTrapProfile} {waitProfile : WaitResumeProfile}
    {before after : State World}
    (execution : Step environment profiles haltProfile waitProfile before .waitClock after) :
    after.world = before.world ∧ after.bus.machine.arch = before.bus.machine.arch := by
  cases execution
  exact ⟨rfl, rfl⟩

theorem completed_wait_saved_ip (profile : WaitResumeProfile) (machine : Machine)
    (nextIP : Word) : (waitRecognitionMachine profile machine nextIP true).arch.ip = nextIP := rfl

theorem wait_resume_never_changes_flags (profile : WaitResumeProfile) (machine : Machine)
    (nextIP : Word) (testReady : Bool) :
    (waitRecognitionMachine profile machine nextIP testReady).arch.flags = machine.arch.flags := rfl

theorem first_ack_blocks_bus_grants {World : Type} (before : State World)
    (after : InterruptLifecycle.State World) (offset : Word) (hold : Bool)
    (phase : after.phase = .acknowledgeFirst offset) :
    BusControl.grantDecision (fromLifecycle before after).bus hold = none := by
  apply BusControl.two_inta_no_grant (fromLifecycle before after).bus hold .first
  simp [fromLifecycle, phase]

theorem second_ack_blocks_bus_grants {World : Type} (before : State World)
    (after : InterruptLifecycle.State World) (offset : Word) (hold : Bool)
    (phase : after.phase = .acknowledgeSecond offset) :
    BusControl.grantDecision (fromLifecycle before after).bus hold = none := by
  apply BusControl.two_inta_no_grant (fromLifecycle before after).bus hold .second
  simp [fromLifecycle, phase]


theorem after_instruction_keeps_final_inputs {World : Type} (before : State World)
    (after : ExecutionPhases.State World) (finalInputs : Inputs) :
    (afterInstruction before after finalInputs).inputs = finalInputs := rfl

theorem after_instruction_keeps_actual_bus_and_world {World : Type} (before : State World)
    (after : ExecutionPhases.State World) (finalInputs : Inputs) :
    (afterInstruction before after finalInputs).bus = after.bus ∧
    (afterInstruction before after finalInputs).world = after.world := ⟨rfl, rfl⟩

end InputControl
end SectorLisp.Intel8086

#print axioms SectorLisp.Intel8086.InputControl.reset_blocks_operation
#print axioms SectorLisp.Intel8086.InputControl.reset_hold_no_device_effect
#print axioms SectorLisp.Intel8086.InputControl.sample_preserves_world
#print axioms SectorLisp.Intel8086.InputControl.halt_wake_preserves_arch

#print axioms SectorLisp.Intel8086.InputControl.reset_priority
#print axioms SectorLisp.Intel8086.InputControl.wait_clock_preserves_arch_and_world
#print axioms SectorLisp.Intel8086.InputControl.completed_wait_saved_ip
#print axioms SectorLisp.Intel8086.InputControl.wait_resume_never_changes_flags

#print axioms SectorLisp.Intel8086.InputControl.first_ack_blocks_bus_grants
#print axioms SectorLisp.Intel8086.InputControl.second_ack_blocks_bus_grants

#print axioms SectorLisp.Intel8086.InputControl.after_instruction_keeps_final_inputs
#print axioms SectorLisp.Intel8086.InputControl.after_instruction_keeps_actual_bus_and_world
