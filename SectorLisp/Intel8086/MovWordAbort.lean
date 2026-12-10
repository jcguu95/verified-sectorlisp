import SectorLisp.Intel8086.EpochInput
import SectorLisp.Intel8086.InputControl
import SectorLisp.Intel8086.OperandBus

namespace SectorLisp.Intel8086
namespace MovWordAbort

/-- Word MOV to memory from register/immediate only. Each plan is tied to
actual decoded operands, selected prefix segment and the consumed prestate.
No memory-to-memory or caller-selected write value is admitted. -/
inductive StoreSource where
  | register (register : Reg)
  | immediate (value : Word)

def StoreSource.asSource : StoreSource → Source .word
  | .register sourceRegister => .operand (.reg sourceRegister)
  | .immediate value => .immediate value

inductive Phase where
  | aligned | lowByte | highByte | completed | resetHeld
  deriving DecidableEq, Repr

structure State (World : Type) where
  original : ArchitecturalState
  destination : EA16
  selected : Option Segment
  source : StoreSource
  frame : ExecutionPhases.State World
  inputs : Inputs
  phase : Phase

def target {World : Type} (state : State World) : BusAccess.Target :=
  .memory (operandAddress state.original state.selected state.destination)

def value {World : Type} (state : State World) : Word :=
  match state.source with
  | .register sourceRegister => state.original.regs sourceRegister
  | .immediate immediate => immediate

def start {World : Type} (bus : BusControl.State) (world : World) (inputs : Inputs)
    (destination : EA16) (selected : Option Segment) (source : StoreSource) : State World :=
  { original := bus.machine.arch
    destination := destination
    selected := selected
    source := source
    frame := ⟨.data, bus, world⟩
    inputs := inputs
    phase := if (BusAccess.Target.memory (operandAddress bus.machine.arch selected destination)).aligned
      then .aligned else .lowByte }

def decodedBus (before : BusControl.State) (consumed : Machine) (raw : RawPrefixes) : BusControl.State :=
  { before with machine := ExecutionData.beginInstruction consumed raw }

/-- Real instruction selection and a prefix-activated exact outer bus.
Parsing requires no future successful data response. selected is constrained
by actual completedContext, and StoreSource is constrained by actual decode. -/
inductive Start {World : Type} (platform : OperandBus.Platform World) :
    InputControl.State World → List PrefetchBus.Event → State World → Prop where
  | decoded (before : InputControl.State World) (consumed : Machine) (readWorld : World)
      (parsed : ExecutionData.Parsed platform before.bus.machine consumed before.world readWorld)
      (destination : EA16) (selected : Option Segment) (source : StoreSource)
      (canOperate : InputControl.CanOperate before) (boundary : before.phase = .boundary)
      (running : before.bus.machine.mode = .running) (consumedRunning : consumed.mode = .running)
      (idle : before.bus.cycleActive = false) (noAcknowledge : before.bus.acknowledge = none)
      (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags
        before.bus.machine.pending before.bus.machine.recognition before.inputs.intr = .executeNext)
      (instruction : parsed.decoded.instruction = .mov .word (.mem destination) source.asSource)
      (context : ExecutionData.completedContext parsed.decoded.rawPrefixes = .ok selected) :
      Start platform before parsed.events
        (start (decodedBus before.bus consumed parsed.decoded.rawPrefixes) readWorld before.inputs
          destination selected source)

def afterResponse {World : Type} (platform : OperandBus.Platform World)
    (before : State World) (bus : BusControl.State) (world : World) (phase : Phase) : State World :=
  { before with
    frame := ⟨.data, ExecutionPhases.refreshed platform bus world, world⟩
    phase := phase }

def resetHeld {World : Type} (before : State World) (inputs : Inputs) : State World :=
  { before with
    frame := { before.frame with
      bus := { before.frame.bus with
        machine := { before.frame.bus.machine with mode := .resetHeld }
        cycleActive := false
        acknowledge := none } }
    inputs := inputs
    phase := .resetHeld }

inductive Event where
  | sampled (inputs : Inputs)
  | control (event : BusControl.Event)
  | response (beat : BusAccess.Beat)
  | reset (inputs : Inputs)

/-- Each write occurs only with that exact device response and a completed
active CPU bus cycle. There is no speculative second write, register/flag
writeback or instruction retirement in this primitive. -/
inductive Step {World : Type} (platform : OperandBus.Platform World) :
    State World → Event → State World → Prop where
  | sampled (before : State World) (inputs : Inputs)
      (active : before.phase ≠ .resetHeld) (low : before.inputs.reset = false)
      (nextLow : inputs.reset = false) :
      Step platform before (.sampled inputs)
        { before with frame := EpochInput.sampleFrame before.frame inputs, inputs := inputs }
  | control (before : State World) (event : BusControl.Event) (bus : BusControl.State)
      (active : before.phase ≠ .resetHeld) (low : before.inputs.reset = false)
      (allowed : EpochInput.ControlEvent event)
      (requests : EpochInput.RequestsMatch before.inputs event)
      (transition : BusControl.Step before.frame.bus before.inputs.hold event bus none) :
      Step platform before (.control event) { before with frame := { before.frame with bus := bus } }
  | aligned (before : State World) (world : World) (bus : BusControl.State)
      (phase : before.phase = .aligned) (low : before.inputs.reset = false)
      (aligned : (target before).aligned = true) (owner : before.frame.bus.machine.busOwner = .cpu)
      (response : platform.bus.step before.frame.world
        (.writeAlignedWord (target before) (value before)) world)
      (cycle : BusControl.Step before.frame.bus before.inputs.hold .busCycleCompleted bus none) :
      Step platform before (.response (.writeAlignedWord (target before) (value before)))
        (afterResponse platform before bus world .completed)
  | lowByte (before : State World) (world : World) (bus : BusControl.State)
      (phase : before.phase = .lowByte) (low : before.inputs.reset = false)
      (odd : (target before).aligned = false) (owner : before.frame.bus.machine.busOwner = .cpu)
      (response : platform.bus.step before.frame.world
        (.writeByte (target before) (BusAccess.lowByte (value before))) world)
      (cycle : BusControl.Step before.frame.bus before.inputs.hold .busCycleCompleted bus none) :
      Step platform before (.response (.writeByte (target before) (BusAccess.lowByte (value before))))
        (afterResponse platform before bus world .highByte)
  | highByte (before : State World) (world : World) (bus : BusControl.State)
      (phase : before.phase = .highByte) (low : before.inputs.reset = false)
      (odd : (target before).aligned = false) (owner : before.frame.bus.machine.busOwner = .cpu)
      (response : platform.bus.step before.frame.world
        (.writeByte (target before).next (BusAccess.highByte (value before))) world)
      (cycle : BusControl.Step before.frame.bus before.inputs.hold .busCycleCompleted bus none) :
      Step platform before (.response (.writeByte (target before).next (BusAccess.highByte (value before))))
        (afterResponse platform before bus world .completed)
  | reset (before : State World) (inputs : Inputs) (high : inputs.reset = true) :
      Step platform before (.reset inputs) (resetHeld before inputs)

inductive Steps {World : Type} (platform : OperandBus.Platform World) :
    State World → List Event → State World → Prop where
  | refl (state : State World) : Steps platform state [] state
  | next {before middle after : State World} {event : Event} {events : List Event} :
      Step platform before event middle → Steps platform middle events after →
      Steps platform before (event :: events) after

/-- Abort requires only an actual finite legal prefix. It never requires a
future successful full write/Action or a device response after RESET. -/
inductive Abort {World : Type} (platform : OperandBus.Platform World) :
    InputControl.State World → List PrefetchBus.Event → List Event → State World → Prop where
  | fromPrefix (before : InputControl.State World) (fetch : List PrefetchBus.Event)
      (highInputs : Inputs) (began middle : State World) (events : List Event)
      (initial : Start platform before fetch began)
      (history : Steps platform began events middle) (high : highInputs.reset = true) :
      Abort platform before fetch (events ++ [.reset highInputs]) (resetHeld middle highInputs)

def asInput {World : Type} (state : State World) : InputControl.State World :=
  { bus := state.frame.bus, world := state.frame.world, inputs := state.inputs
    previousReset := false, phase := .boundary }

inductive Export {World : Type} : State World → InputControl.State World → Prop where
  | held (state : State World) (phase : state.phase = .resetHeld)
      (high : state.inputs.reset = true) :
      Export state (InputControl.resetHeld (asInput state) state.inputs)

theorem target_is_frozen_prestate {World : Type} (state : State World) :
    target state = .memory (operandAddress state.original state.selected state.destination) := rfl

theorem target_uses_frozen_operand {World : Type} (state : State World) :
    OperandBus.freeze state.original state.selected (Operand.mem state.destination : Operand .word) =
      .memory (operandAddress state.original state.selected state.destination) := rfl

theorem register_source_is_actual_prestate {World : Type} (state : State World) (register : Reg)
    (source : state.source = .register register) : value state = state.original.regs register := by
  simp [value, source]

theorem immediate_source_is_actual_decoded_value {World : Type} (state : State World) (immediate : Word)
    (source : state.source = .immediate immediate) : value state = immediate := by
  simp [value, source]

theorem reset_preserves_completed_effects {World : Type} (state : State World) (inputs : Inputs) :
    (resetHeld state inputs).frame.world = state.frame.world ∧
    (resetHeld state inputs).frame.bus.machine.arch = state.frame.bus.machine.arch := ⟨rfl, rfl⟩

theorem reset_does_not_retire_di_cx {World : Type} (state : State World) (inputs : Inputs) :
    (resetHeld state inputs).frame.bus.machine.arch.regs .di = state.frame.bus.machine.arch.regs .di ∧
    (resetHeld state inputs).frame.bus.machine.arch.regs .cx = state.frame.bus.machine.arch.regs .cx :=
  ⟨rfl, rfl⟩

theorem original_is_frozen {World : Type} {platform : OperandBus.Platform World}
    {before after : State World} {event : Event} (step : Step platform before event after) :
    after.original = before.original := by
  cases step <;> rfl

theorem reset_blocks_nonreset_step {World : Type} {platform : OperandBus.Platform World}
    {before after : State World} {event : Event} (phase : before.phase = .resetHeld)
    (step : Step platform before event after) :
    ∃ inputs, event = .reset inputs := by
  cases step <;> simp_all


/-- Only an actual response event changes the device world; reset and
sampling/arbitration cannot create an unperformed write effect. -/
theorem no_response_no_device_effect {World : Type}
    {platform : OperandBus.Platform World} {before after : State World} {event : Event}
    (step : Step platform before event after)
    (notResponse : ∀ beat, event ≠ .response beat) :
    after.frame.world = before.frame.world := by
  cases step
  all_goals first | rfl | exact False.elim (notResponse _ rfl)


/-- This MOV memory-store primitive has no architectural register writeback.
RESET cannot invent register updates or roll back completed memory effects. -/
theorem step_has_no_register_writeback {World : Type}
    {platform : OperandBus.Platform World} {before after : State World} {event : Event}
    (step : Step platform before event after) :
    after.frame.bus.machine.arch.regs = before.frame.bus.machine.arch.regs := by
  cases step
  all_goals first
    | rfl
    | have frame := BusControl.step_preserves_execution (by assumption)
      simpa only [afterResponse, ExecutionPhases.refreshed, OperandBus.refresh] using
        congrArg (fun arch : ArchitecturalState => arch.regs) frame.1

theorem prefix_has_no_register_writeback {World : Type}
    {platform : OperandBus.Platform World} {before after : State World} {events : List Event}
    (history : Steps platform before events after) :
    after.frame.bus.machine.arch.regs = before.frame.bus.machine.arch.regs := by
  induction history with
  | refl state => rfl
  | next step rest ih => exact ih.trans (step_has_no_register_writeback step)


theorem plan_is_frozen {World : Type} {platform : OperandBus.Platform World}
    {before after : State World} {event : Event} (step : Step platform before event after) :
    after.destination = before.destination ∧ after.selected = before.selected ∧
    after.source = before.source := by
  cases step <;> exact ⟨rfl, rfl, rfl⟩

theorem decoded_bus_preserves_arbitration (before : BusControl.State) (consumed : Machine)
    (raw : RawPrefixes) :
    (decodedBus before consumed raw).pendingRequest0 = before.pendingRequest0 ∧
    (decodedBus before consumed raw).pendingRequest1 = before.pendingRequest1 ∧
    (decodedBus before consumed raw).cycleActive = before.cycleActive ∧
    (decodedBus before consumed raw).acknowledge = before.acknowledge := ⟨rfl, rfl, rfl, rfl⟩

theorem append_actual_reset {World : Type} {platform : OperandBus.Platform World}
    {before middle : State World} {events : List Event} (history : Steps platform before events middle)
    (inputs : Inputs) (high : inputs.reset = true) :
    Steps platform before (events ++ [.reset inputs]) (resetHeld middle inputs) := by
  induction history with
  | refl state => exact Steps.next (Step.reset state inputs high) (Steps.refl _)
  | next step rest ih => exact Steps.next step ih

theorem lawful_prefix_reset_export {World : Type} (platform : OperandBus.Platform World)
    (before : InputControl.State World) (fetch : List PrefetchBus.Event)
    (began middle : State World) (events : List Event)
    (initial : Start platform before fetch began) (history : Steps platform began events middle)
    (inputs : Inputs) (high : inputs.reset = true) :
    Abort platform before fetch (events ++ [.reset inputs]) (resetHeld middle inputs) ∧
    Steps platform began (events ++ [.reset inputs]) (resetHeld middle inputs) ∧
    Export (resetHeld middle inputs)
      (InputControl.resetHeld (asInput (resetHeld middle inputs)) inputs) := by
  refine ⟨Abort.fromPrefix before fetch inputs began middle events initial history high,
    append_actual_reset history inputs high, ?_⟩
  exact Export.held (resetHeld middle inputs) rfl high


theorem step_preserves_original_flags {World : Type}
    {platform : OperandBus.Platform World} {before after : State World} {event : Event}
    (step : Step platform before event after) :
    after.frame.bus.machine.arch.flags = before.frame.bus.machine.arch.flags := by
  cases step
  all_goals first
    | rfl
    | have frame := BusControl.step_preserves_execution (by assumption)
      simpa only [afterResponse, ExecutionPhases.refreshed, OperandBus.refresh] using
        congrArg (fun arch : ArchitecturalState => arch.flags) frame.1

theorem prefix_preserves_original_flags {World : Type}
    {platform : OperandBus.Platform World} {before after : State World} {events : List Event}
    (history : Steps platform before events after) :
    after.frame.bus.machine.arch.flags = before.frame.bus.machine.arch.flags := by
  induction history with
  | refl state => rfl
  | next step rest ih => exact ih.trans (step_preserves_original_flags step)

theorem decoded_lock_is_active (before : BusControl.State) (consumed : Machine)
    (raw : RawPrefixes) (present : ExecutionData.hasLock raw = true) :
    (decodedBus before consumed raw).machine.locked = true :=
  ExecutionData.prefix_lock_active consumed raw present

theorem source_cannot_be_memory (source : StoreSource) :
    ∀ address : EA16, source.asSource ≠ .operand (.mem address) := by
  cases source <;> intro address equal <;> cases equal

/- These relations stop at completed bus-response boundaries. RESET during
an uncompleted T1/T2/T3/Tw transaction, successful MOV completion/retirement correspondence, other instruction
families and physical INTA cycles remain OPEN. No complete CPU/silicon theorem is claimed. -/

end MovWordAbort
end SectorLisp.Intel8086

#print axioms SectorLisp.Intel8086.MovWordAbort.target_is_frozen_prestate
#print axioms SectorLisp.Intel8086.MovWordAbort.register_source_is_actual_prestate
#print axioms SectorLisp.Intel8086.MovWordAbort.reset_preserves_completed_effects
#print axioms SectorLisp.Intel8086.MovWordAbort.reset_does_not_retire_di_cx
#print axioms SectorLisp.Intel8086.MovWordAbort.original_is_frozen
#print axioms SectorLisp.Intel8086.MovWordAbort.reset_blocks_nonreset_step

#print axioms SectorLisp.Intel8086.MovWordAbort.no_response_no_device_effect

#print axioms SectorLisp.Intel8086.MovWordAbort.step_has_no_register_writeback
#print axioms SectorLisp.Intel8086.MovWordAbort.prefix_has_no_register_writeback

#print axioms SectorLisp.Intel8086.MovWordAbort.target_uses_frozen_operand
#print axioms SectorLisp.Intel8086.MovWordAbort.immediate_source_is_actual_decoded_value
#print axioms SectorLisp.Intel8086.MovWordAbort.plan_is_frozen
#print axioms SectorLisp.Intel8086.MovWordAbort.decoded_bus_preserves_arbitration
#print axioms SectorLisp.Intel8086.MovWordAbort.append_actual_reset
#print axioms SectorLisp.Intel8086.MovWordAbort.lawful_prefix_reset_export

#print axioms SectorLisp.Intel8086.MovWordAbort.step_preserves_original_flags
#print axioms SectorLisp.Intel8086.MovWordAbort.prefix_preserves_original_flags
#print axioms SectorLisp.Intel8086.MovWordAbort.decoded_lock_is_active
#print axioms SectorLisp.Intel8086.MovWordAbort.source_cannot_be_memory
