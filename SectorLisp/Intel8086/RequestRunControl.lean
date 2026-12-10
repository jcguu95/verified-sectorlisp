import SectorLisp.Intel8086.DivideExceptionDispatch
import SectorLisp.Intel8086.RepeatControl

namespace SectorLisp.Intel8086
namespace RequestRunControl

abbrev Ordinary (World : Type) := DivideExceptionDispatch.Boundary World

structure Repeating (World : Type) where
  core : RepeatControl.State World
  awaiting : Bool

inductive State (World : Type) where
  | ordinary (state : Ordinary World)
  | repeating (state : Repeating World)

/-- Only actual global execution start introduces a fresh token. Ordinary
instruction/REP entry, body completion and export never reset it. -/
def initial {World : Type} (state : InputControl.State World) : State World :=
  .ordinary (DivideExceptionDispatch.initial state)

def ordinaryView {World : Type} (before : Ordinary World) : RequestObservation.State World :=
  ⟨⟨.data, before.input.bus, before.input.world⟩, before.input.inputs, before.awaiting⟩

def repeatingView {World : Type} (before : Repeating World) : RequestObservation.State World :=
  ⟨⟨.data, before.core.bus, before.core.world⟩, before.core.inputs, before.awaiting⟩

/-- This view is administrative input/arbitration only; it asserts no typed
instruction data action or clock phase. New data cycles remain in the actual
instruction/primitive epoch below, not in a free global interleaving. -/
def Administrative : RequestObservation.Event → Prop
  | .observed _ | .consumedMaximum _ _ | .consumedMinimum => True
  | .control event => match event with
    | .grantDma | .grantRequest0 | .grantRequest1
      | .releaseDma | .releaseRequest0 | .releaseRequest1 => True
    | _ => False

def afterOrdinaryObservation {World : Type} (before : Ordinary World)
    (after : RequestObservation.State World) : Ordinary World :=
  ⟨{ before.input with bus := after.frame.bus, world := after.frame.world, inputs := after.inputs }, after.awaiting⟩

def afterRepeatingObservation {World : Type} (before : Repeating World)
    (after : RequestObservation.State World) : Repeating World :=
  ⟨{ before.core with bus := after.frame.bus, world := after.frame.world, inputs := after.inputs }, after.awaiting⟩

def retireOrdinary {World : Type} (profiles : ExecutionData.Profiles) (instruction : Instruction)
    (before : Ordinary World) (dataEnd : RequestEpochInput.State World)
    (actualArch : ArchitecturalState) : Ordinary World :=
  let returned := ExecutionPhases.retire profiles instruction before.input.bus.machine dataEnd.frame actualArch
  let returnedInput := InputControl.afterInstruction before.input returned dataEnd.inputs
  ⟨returnedInput, dataEnd.awaiting⟩

inductive OrdinaryEpoch {World : Type} (platform : OperandBus.Platform World)
    (profiles : ExecutionData.Profiles) : Ordinary World → List PrefetchBus.Event →
    List RequestEpochInput.Event → List BusAccess.Beat → Ordinary World → Prop where
  | actual (before : Ordinary World) (consumed : Machine) (readWorld : World)
      (parsed : ExecutionData.Parsed platform before.input.bus.machine consumed before.input.world readWorld)
      (selected : Option Segment) (events : List RequestEpochInput.Event) (beats : List BusAccess.Beat)
      (dataEnd : RequestEpochInput.State World) (actualArch : ArchitecturalState)
      (idle : before.input.bus.cycleActive = false) (noAck : before.input.bus.acknowledge = none)
      (context : ExecutionData.completedContext parsed.decoded.rawPrefixes = .ok selected)
      (history : RequestEpochInput.Steps platform
        (DivideExceptionDispatch.beginData before consumed readWorld parsed.decoded.rawPrefixes) events beats dataEnd)
      (action : ExecutionData.Action platform profiles selected parsed.decoded.length parsed.decoded.instruction
        consumed.arch readWorld beats actualArch dataEnd.frame.world)
      (finalLow : dataEnd.inputs.reset = false) (finalRunning : dataEnd.frame.bus.machine.mode = .running)
      (finalIdle : dataEnd.frame.bus.cycleActive = false) (finalNoAck : dataEnd.frame.bus.acknowledge = none) :
      OrdinaryEpoch platform profiles before parsed.events events beats
        (retireOrdinary profiles parsed.decoded.instruction before dataEnd actualArch)

def afterPrimitive {World : Type} (before : Repeating World) (dataEnd : RequestEpochInput.State World)
    (arch : ArchitecturalState) (continues : Bool) : Repeating World :=
  ⟨RepeatControl.afterPrimitive before.core dataEnd.frame.bus arch dataEnd.frame.world dataEnd.inputs continues,
    dataEnd.awaiting⟩

/-- Only EU-only transitions may reuse an old RepeatControl.Step.
Old sampled/arbitration/primitive/INTA/entry-beat constructors are deliberately
not admitted as alternate paths around the actual request-aware epoch. -/
def PureRepeat : RepeatControl.Event → Prop
  | .resumed | .completed | .entered _ => True
  | _ => False

inductive Event where
  | ordinaryObserved (event : RequestObservation.Event)
  | repeatingObserved (event : RequestObservation.Event)
  | ordinaryExecuted (fetch : List PrefetchBus.Event) (events : List RequestEpochInput.Event) (beats : List BusAccess.Beat)
  | divideFault (fetch : List PrefetchBus.Event) (events : List RequestEpochInput.Event) (beats : List BusAccess.Beat)
  | repeatStarted (fetch : List PrefetchBus.Event)
  | primitive (events : List RequestEpochInput.Event) (beats : List BusAccess.Beat)
  | pureRepeat (event : RepeatControl.Event)
  | exported

inductive Step {World : Type} (environment : InterruptLifecycle.Environment World)
    (profiles : ExecutionData.Profiles) : State World → Event → State World → Prop where
  | ordinaryObserved (before : Ordinary World) (after : RequestObservation.State World)
      (event : RequestObservation.Event) (allowed : Administrative event)
      (canOperate : InputControl.CanOperate before.input)
      (actual : RequestObservation.Step (ordinaryView before) event after) :
      Step environment profiles (.ordinary before) (.ordinaryObserved event)
        (.ordinary (afterOrdinaryObservation before after))
  | repeatingObserved (before : Repeating World) (after : RequestObservation.State World)
      (event : RequestObservation.Event) (allowed : Administrative event)
      (running : before.core.bus.machine.mode = .running)
      (actual : RequestObservation.Step (repeatingView before) event after) :
      Step environment profiles (.repeating before) (.repeatingObserved event)
        (.repeating (afterRepeatingObservation before after))
  | ordinaryExecuted (before after : Ordinary World) (fetch : List PrefetchBus.Event)
      (events : List RequestEpochInput.Event) (beats : List BusAccess.Beat)
      (canOperate : InputControl.CanOperate before.input) (boundary : before.input.phase = .boundary)
      (running : before.input.bus.machine.mode = .running)
      (decision : InterruptControl.chooseBoundary before.input.bus.machine.arch.flags
        before.input.bus.machine.pending before.input.bus.machine.recognition before.input.inputs.intr = .executeNext)
      (actual : OrdinaryEpoch environment.platform profiles before fetch events beats after) :
      Step environment profiles (.ordinary before) (.ordinaryExecuted fetch events beats) (.ordinary after)
  | divideFault (before after : Ordinary World) (fetch : List PrefetchBus.Event)
      (events : List RequestEpochInput.Event) (beats : List BusAccess.Beat)
      (actual : DivideExceptionDispatch.FaultEpoch environment.platform profiles.trapSampling
        before fetch events beats after) :
      Step environment profiles (.ordinary before) (.divideFault fetch events beats) (.ordinary after)
  | repeatStarted (before : Ordinary World) (after : RepeatControl.State World)
      (fetch : List PrefetchBus.Event) (canOperate : InputControl.CanOperate before.input)
      (boundary : before.input.phase = .boundary)
      (actual : RepeatControl.Start environment.platform before.input.bus before.input.world before.input.inputs fetch after) :
      Step environment profiles (.ordinary before) (.repeatStarted fetch) (.repeating ⟨after, before.awaiting⟩)
  | primitive (before : Repeating World) (dataEnd : RequestEpochInput.State World)
      (arch : ArchitecturalState) (events : List RequestEpochInput.Event) (beats : List BusAccess.Beat)
      (continues : Bool) (phase : before.core.phase = .iteration) (low : before.core.inputs.reset = false)
      (history : RequestEpochInput.Steps environment.platform (repeatingView before) events beats dataEnd)
      (finalLow : dataEnd.inputs.reset = false) (finalRunning : dataEnd.frame.bus.machine.mode = .running)
      (idle : dataEnd.frame.bus.cycleActive = false) (noAck : dataEnd.frame.bus.acknowledge = none)
      (body : StringBus.RepeatStep environment.platform (RepeatControl.selected before.core)
        before.core.context.repeatKind before.core.context.operation before.core.context.width
        before.core.bus.machine.arch before.core.world beats arch dataEnd.frame.world continues) :
      Step environment profiles (.repeating before) (.primitive events beats)
        (.repeating (afterPrimitive before dataEnd arch continues))
  | pureRepeat (before after : RepeatControl.State World) (awaiting : Bool) (event : RepeatControl.Event)
      (allowed : PureRepeat event) (actual : RepeatControl.Step environment profiles before event after) :
      Step environment profiles (.repeating ⟨before, awaiting⟩) (.pureRepeat event) (.repeating ⟨after, awaiting⟩)
  | exported (before : Repeating World) (after : InputControl.State World)
      (actual : RepeatControl.Export before.core after) :
      Step environment profiles (.repeating before) .exported (.ordinary ⟨after, before.awaiting⟩)

inductive Steps {World : Type} (environment : InterruptLifecycle.Environment World)
    (profiles : ExecutionData.Profiles) : State World → List Event → State World → Prop where
  | refl (state : State World) : Steps environment profiles state [] state
  | next {before middle after : State World} {event : Event} {events : List Event}
      (step : Step environment profiles before event middle)
      (rest : Steps environment profiles middle events after) :
      Steps environment profiles before (event :: events) after

theorem ordinary_retirement_carries_actual_inputs_and_token {World : Type}
    (profiles : ExecutionData.Profiles) (instruction : Instruction) (before : Ordinary World)
    (dataEnd : RequestEpochInput.State World) (arch : ArchitecturalState) :
    (retireOrdinary profiles instruction before dataEnd arch).input.inputs = dataEnd.inputs ∧
    (retireOrdinary profiles instruction before dataEnd arch).awaiting = dataEnd.awaiting := ⟨rfl, rfl⟩

theorem primitive_carries_actual_inputs_and_token {World : Type} (before : Repeating World)
    (dataEnd : RequestEpochInput.State World) (arch : ArchitecturalState) (continues : Bool) :
    (afterPrimitive before dataEnd arch continues).core.inputs = dataEnd.inputs ∧
    (afterPrimitive before dataEnd arch continues).awaiting = dataEnd.awaiting := ⟨rfl, rfl⟩

theorem ordinary_administration_keeps_world {World : Type} (before : Ordinary World)
    (after : RequestObservation.State World) (event : RequestObservation.Event)
    (actual : RequestObservation.Step (ordinaryView before) event after) :
    (afterOrdinaryObservation before after).input.world = before.input.world :=
  RequestObservation.step_preserves_world actual

/- Additive candidate, not a full global controller. RESET/release (including interrupted REP),
WAIT/HLT, per-beat fetch/INTA/interrupt entry, physical pulse classification
and unfinished T1/Tw remain OPEN. REP EU stop/export are actual old guarded
transitions; unfinished REP is never exported as successful identity. Handler
ready export needs an actually reached handler-ready state, not an initial
free endpoint. Preserve observation token in those future paths as well. -/

end RequestRunControl
end SectorLisp.Intel8086

#print axioms SectorLisp.Intel8086.RequestRunControl.ordinary_retirement_carries_actual_inputs_and_token
#print axioms SectorLisp.Intel8086.RequestRunControl.primitive_carries_actual_inputs_and_token
#print axioms SectorLisp.Intel8086.RequestRunControl.ordinary_administration_keeps_world
