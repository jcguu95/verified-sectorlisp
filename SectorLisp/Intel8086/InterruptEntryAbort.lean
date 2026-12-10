import SectorLisp.Intel8086.InterruptLifecycle
import SectorLisp.Intel8086.EpochInput
import SectorLisp.Intel8086.InputControl

namespace SectorLisp.Intel8086
namespace InterruptEntryAbort

/-- Frozen pending high-byte write. It is created only by an actual first
byte response of a legal push; it is not a caller-selected future outcome. -/
structure PendingHigh where
  target : BusAccess.Target
  value : Word
  next : InterruptBus.Phase

structure State (World : Type) where
  frame : InterruptBus.Frame World
  bus : BusControl.State
  inputs : Inputs
  pendingHigh : Option PendingHigh
  held : Bool

/-- Start from an actual lifecycle entering frame. The caller must compose
its actual lifecycle history; this kernel introduces no INTA response/vector
or arbitrary saved IP. Original FLAGS/CS/IP context is retained unchanged. -/
inductive Start {World : Type} : InterruptLifecycle.State World → BusControl.State → State World → Prop where
  | entering (life : InterruptLifecycle.State World) (bus : BusControl.State)
      (cause : InterruptControl.Cause) (frame : InterruptBus.Frame World)
      (entering : life.phase = .entering cause frame)
      (first : frame.phase = .saveFlags) (coherent : bus.machine = life.machine)
      (actualArch : frame.arch = life.machine.arch) (actualWorld : frame.world = life.world)
      (idle : bus.cycleActive = false) (noAcknowledge : bus.acknowledge = none)
      (low : life.inputs.reset = false) :
      Start life bus ⟨frame, bus, life.inputs, none, false⟩

def stackTarget {World : Type} (state : State World) : BusAccess.Target :=
  .memory (InterruptBus.stackAddress state.frame.arch)

/-- The detailed 2-46 order is unchanged: FLAGS; disable IF/TF; CS; vector
CS read; IP; vector IP read. Reserved FLAGS image choices use Encodes and do
not supply a desired handler or successful device endpoint. -/
inductive PushPlan {World : Type} (state : State World) : Word → InterruptBus.Phase → Prop where
  | flags (image : Word) (phase : state.frame.phase = .saveFlags)
      (valid : FlagsImage.Encodes state.frame.context.originalFlags image) :
      PushPlan state image .disableControl
  | cs (phase : state.frame.phase = .saveCS) :
      PushPlan state state.frame.context.originalCS .loadCS
  | ip (phase : state.frame.phase = .saveIP) :
      PushPlan state state.frame.context.returnOffset .loadIP

def install {World : Type} (before : State World) (frame : InterruptBus.Frame World)
    (bus : BusControl.State) : State World :=
  { before with
    frame := frame
    bus := { bus with machine := { bus.machine with arch := frame.arch } }
    pendingHigh := none }

def afterLow {World : Type} (platform : OperandBus.Platform World) (before : State World)
    (bus : BusControl.State) (world : World) (value : Word) (next : InterruptBus.Phase) : State World :=
  let frame := { before.frame with
    arch := OperandBus.refresh platform before.frame.arch world
    world := world }
  { (install before frame bus) with pendingHigh := some ⟨stackTarget before, value, next⟩ }

def resetHeld {World : Type} (before : State World) (inputs : Inputs) : State World :=
  { before with
    bus := { before.bus with
      machine := { before.bus.machine with mode := .resetHeld }
      cycleActive := false
      acknowledge := none }
    inputs := inputs
    held := true }

def asInput {World : Type} (state : State World) : InputControl.State World :=
  { bus := state.bus, world := state.frame.world, inputs := state.inputs
    previousReset := false, phase := .boundary }

inductive Event where
  | sampled (inputs : Inputs)
  | control (event : BusControl.Event)
  | response (beat : BusAccess.Beat)
  | disabledControl
  | reset (inputs : Inputs)

/-- Only exact planned device beats are performed. Odd stack writes expose
both completed byte boundaries, preserving the first byte if RESET interrupts
before the second. No future successful full push or handler is assumed. -/
inductive Step {World : Type} (platform : OperandBus.Platform World) :
    State World → Event → State World → Prop where
  | sampled (before : State World) (inputs : Inputs)
      (active : before.held = false) (low : before.inputs.reset = false) (nextLow : inputs.reset = false) :
      Step platform before (.sampled inputs)
        { before with bus := (InputControl.sampled (asInput before) inputs).bus, inputs := inputs }
  | control (before : State World) (event : BusControl.Event) (bus : BusControl.State)
      (active : before.held = false) (low : before.inputs.reset = false)
      (allowed : EpochInput.ControlEvent event) (requests : EpochInput.RequestsMatch before.inputs event)
      (transition : BusControl.Step before.bus before.inputs.hold event bus none) :
      Step platform before (.control event) { before with bus := bus }
  | pushAligned (before : State World) (value : Word) (next : InterruptBus.Phase)
      (world : World) (bus : BusControl.State)
      (active : before.held = false) (low : before.inputs.reset = false)
      (idlePlan : before.pendingHigh = none) (plan : PushPlan before value next)
      (aligned : (stackTarget before).aligned = true) (owner : before.bus.machine.busOwner = .cpu)
      (response : platform.bus.step before.frame.world (.writeAlignedWord (stackTarget before) value) world)
      (cycle : BusControl.Step before.bus before.inputs.hold .busCycleCompleted bus none) :
      Step platform before (.response (.writeAlignedWord (stackTarget before) value))
        (install before (InterruptBus.afterPush platform before.frame world next) bus)
  | pushLow (before : State World) (value : Word) (next : InterruptBus.Phase)
      (world : World) (bus : BusControl.State)
      (active : before.held = false) (low : before.inputs.reset = false)
      (idlePlan : before.pendingHigh = none) (plan : PushPlan before value next)
      (odd : (stackTarget before).aligned = false) (owner : before.bus.machine.busOwner = .cpu)
      (response : platform.bus.step before.frame.world
        (.writeByte (stackTarget before) (BusAccess.lowByte value)) world)
      (cycle : BusControl.Step before.bus before.inputs.hold .busCycleCompleted bus none) :
      Step platform before (.response (.writeByte (stackTarget before) (BusAccess.lowByte value)))
        (afterLow platform before bus world value next)
  | pushHigh (before : State World) (pending : PendingHigh) (world : World) (bus : BusControl.State)
      (active : before.held = false) (low : before.inputs.reset = false)
      (plan : before.pendingHigh = some pending) (owner : before.bus.machine.busOwner = .cpu)
      (response : platform.bus.step before.frame.world
        (.writeByte pending.target.next (BusAccess.highByte pending.value)) world)
      (cycle : BusControl.Step before.bus before.inputs.hold .busCycleCompleted bus none) :
      Step platform before (.response (.writeByte pending.target.next (BusAccess.highByte pending.value)))
        (install before (InterruptBus.afterPush platform before.frame world pending.next) bus)
  | disableControl (before : State World) (active : before.held = false)
      (low : before.inputs.reset = false) (idlePlan : before.pendingHigh = none)
      (phase : before.frame.phase = .disableControl) :
      Step platform before .disabledControl
        (install before (InterruptBus.disableControl before.frame) before.bus)
  | readCS (before : State World) (value : Word) (world : World) (bus : BusControl.State)
      (active : before.held = false) (low : before.inputs.reset = false)
      (idlePlan : before.pendingHigh = none) (phase : before.frame.phase = .loadCS)
      (owner : before.bus.machine.busOwner = .cpu)
      (aligned : (BusAccess.Target.memory (InterruptBus.vectorAddress before.frame.context + 2)).aligned = true)
      (response : platform.bus.step before.frame.world
        (.readAlignedWord (.memory (InterruptBus.vectorAddress before.frame.context + 2)) value) world)
      (cycle : BusControl.Step before.bus before.inputs.hold .busCycleCompleted bus none) :
      Step platform before
        (.response (.readAlignedWord (.memory (InterruptBus.vectorAddress before.frame.context + 2)) value))
        (install before (InterruptBus.afterReadCS platform before.frame value world) bus)
  | readIP (before : State World) (value : Word) (world : World) (bus : BusControl.State)
      (active : before.held = false) (low : before.inputs.reset = false)
      (idlePlan : before.pendingHigh = none) (phase : before.frame.phase = .loadIP)
      (owner : before.bus.machine.busOwner = .cpu)
      (aligned : (BusAccess.Target.memory (InterruptBus.vectorAddress before.frame.context)).aligned = true)
      (response : platform.bus.step before.frame.world
        (.readAlignedWord (.memory (InterruptBus.vectorAddress before.frame.context)) value) world)
      (cycle : BusControl.Step before.bus before.inputs.hold .busCycleCompleted bus none) :
      Step platform before
        (.response (.readAlignedWord (.memory (InterruptBus.vectorAddress before.frame.context)) value))
        (install before (InterruptBus.afterReadIP platform before.frame value world) bus)
  | reset (before : State World) (inputs : Inputs) (high : inputs.reset = true) :
      Step platform before (.reset inputs) (resetHeld before inputs)

inductive Steps {World : Type} (platform : OperandBus.Platform World) :
    State World → List Event → State World → Prop where
  | refl (state : State World) : Steps platform state [] state
  | next {before middle after : State World} {event : Event} {events : List Event} :
      Step platform before event middle → Steps platform middle events after →
      Steps platform before (event :: events) after

inductive Abort {World : Type} (platform : OperandBus.Platform World) :
    InterruptLifecycle.State World → BusControl.State → List Event → State World → Prop where
  | fromPrefix (life : InterruptLifecycle.State World) (bus : BusControl.State)
      (began middle : State World) (events : List Event) (inputs : Inputs)
      (initial : Start life bus began) (history : Steps platform began events middle)
      (high : inputs.reset = true) :
      Abort platform life bus (events ++ [.reset inputs]) (resetHeld middle inputs)

inductive Export {World : Type} : State World → InputControl.State World → Prop where
  | held (state : State World) (high : state.inputs.reset = true) (held : state.held = true) :
      Export state (InputControl.resetHeld (asInput state) state.inputs)

theorem stack_uses_current_ss_sp {World : Type} (state : State World) :
    stackTarget state = .memory (SectorLisp.X86.physical
      (state.frame.arch.segments .ss) (state.frame.arch.regs .sp - 2)) := rfl

theorem reset_preserves_completed_effects {World : Type} (state : State World) (inputs : Inputs) :
    (resetHeld state inputs).frame.world = state.frame.world ∧
    (resetHeld state inputs).frame.arch = state.frame.arch ∧
    (resetHeld state inputs).bus.machine.arch = state.bus.machine.arch := ⟨rfl, rfl, rfl⟩

theorem partial_low_keeps_sp {World : Type} (platform : OperandBus.Platform World)
    (state : State World) (bus : BusControl.State) (world : World) (value : Word) (next : InterruptBus.Phase) :
    (afterLow platform state bus world value next).frame.arch.regs .sp = state.frame.arch.regs .sp := rfl

theorem entry_context_is_frozen {World : Type} {platform : OperandBus.Platform World}
    {before after : State World} {event : Event} (step : Step platform before event after) :
    after.frame.context = before.frame.context := by
  cases step <;> rfl

theorem no_response_no_device_effect {World : Type} {platform : OperandBus.Platform World}
    {before after : State World} {event : Event} (step : Step platform before event after)
    (notResponse : ∀ beat, event ≠ .response beat) :
    after.frame.world = before.frame.world := by
  cases step
  all_goals first | rfl | exact False.elim (notResponse _ rfl)

theorem held_blocks_nonreset_step {World : Type} {platform : OperandBus.Platform World}
    {before after : State World} {event : Event} (held : before.held = true)
    (step : Step platform before event after) : ∃ inputs, event = .reset inputs := by
  cases step <;> simp_all

/- Completed-beat boundary kernel only. Actual lifecycle provenance across
the two INTA responses, physical cycle binding, full entry correspondence,
RESET in an uncompleted T1/Tw, and handler-ready composition remain OPEN. -/

end InterruptEntryAbort
end SectorLisp.Intel8086

#print axioms SectorLisp.Intel8086.InterruptEntryAbort.stack_uses_current_ss_sp
#print axioms SectorLisp.Intel8086.InterruptEntryAbort.reset_preserves_completed_effects
#print axioms SectorLisp.Intel8086.InterruptEntryAbort.partial_low_keeps_sp
#print axioms SectorLisp.Intel8086.InterruptEntryAbort.entry_context_is_frozen
#print axioms SectorLisp.Intel8086.InterruptEntryAbort.no_response_no_device_effect
#print axioms SectorLisp.Intel8086.InterruptEntryAbort.held_blocks_nonreset_step
