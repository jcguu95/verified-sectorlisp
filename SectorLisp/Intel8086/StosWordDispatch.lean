import SectorLisp.Intel8086.StosWordAbort
import SectorLisp.Intel8086.RepeatControl
import SectorLisp.Intel8086.RunControl

namespace SectorLisp.Intel8086
namespace StosWordDispatch

/-- The actual outer arbitration state is retained through the consumed
machine update and prefix activation. readWorld includes actual fetch effects. -/
def decodedBus (before : BusControl.State) (consumed : Machine)
    (raw : RawPrefixes) : BusControl.State :=
  { before with machine := ExecutionData.beginInstruction consumed raw }

def decodedState {World : Type} (before : InputControl.State World) (consumed : Machine)
    (readWorld : World) (raw : RawPrefixes) : StosWordAbort.State World :=
  StosWordAbort.start (decodedBus before.bus consumed raw) readWorld before.inputs

/-- Ordinary STOSW starts only from a real successful parse of consumed
bytes. This premise does not require a future data Action/device response.
Unsupported prefix contexts cannot be silently accepted as identity actions. -/
inductive FromDecoded {World : Type} (platform : OperandBus.Platform World) :
    InputControl.State World → List PrefetchBus.Event → StosWordAbort.State World → Prop where
  | parsed (before : InputControl.State World) (consumed : Machine) (readWorld : World)
      (parsed : ExecutionData.Parsed platform before.bus.machine consumed before.world readWorld)
      (canOperate : InputControl.CanOperate before) (boundary : before.phase = .boundary)
      (running : before.bus.machine.mode = .running) (consumedRunning : consumed.mode = .running)
      (idle : before.bus.cycleActive = false) (noAcknowledge : before.bus.acknowledge = none)
      (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags
        before.bus.machine.pending before.bus.machine.recognition before.inputs.intr = .executeNext)
      (instruction : parsed.decoded.instruction = .string .stos .word)
      (selected : Option Segment)
      (context : ExecutionData.completedContext parsed.decoded.rawPrefixes = .ok selected) :
      FromDecoded platform before parsed.events
        (decodedState before consumed readWorld parsed.decoded.rawPrefixes)

/-- REP already owns an actual consumed parse context. The pending primitive
must be STOSW with nonzero CX and documented F3 repetition. Prefix LOCK is
retained from that live context; no new synthetic parse or value is supplied. -/
inductive FromRepeat {World : Type} : RepeatControl.State World → StosWordAbort.State World → Prop where
  | iteration (before : RepeatControl.State World)
      (phase : before.phase = .iteration) (operation : before.context.operation = .stos)
      (width : before.context.width = .word) (nonempty : before.bus.machine.arch.regs .cx ≠ 0)
      (kind : before.context.repeatKind = .f3) (running : before.bus.machine.mode = .running)
      (idle : before.bus.cycleActive = false) (noAcknowledge : before.bus.acknowledge = none)
      (noReset : before.inputs.reset = false)
      (prefixLock : ExecutionData.hasLock before.context.raw = true → before.bus.machine.locked = true) :
      FromRepeat before (StosWordAbort.start before.bus before.world before.inputs)

inductive Source (World : Type) where
  | ordinary (state : InputControl.State World)
  | repeating (state : RepeatControl.State World)

inductive Started {World : Type} (platform : OperandBus.Platform World) :
    Source World → List PrefetchBus.Event → StosWordAbort.State World → Prop where
  | decoded {before : InputControl.State World} {fetch : List PrefetchBus.Event}
      {after : StosWordAbort.State World} (start : FromDecoded platform before fetch after) :
      Started platform (.ordinary before) fetch after
  | repeated {before : RepeatControl.State World} {after : StosWordAbort.State World}
      (start : FromRepeat before after) : Started platform (.repeating before) [] after

/-- Only actual primitive Steps and its held-state Export connect the lawful
source to ordinary reset recovery. No uncompleted STOSW is retired as a
completed REP/ordinary instruction. Existing RunControl may wrap the returned
InputControl reset/release steps after this finite abort path. -/
inductive AbortToInput {World : Type} (platform : OperandBus.Platform World) :
    Source World → List PrefetchBus.Event → List StosWordAbort.Event → InputControl.State World → Prop where
  | actual {source : Source World} {fetch : List PrefetchBus.Event}
      {began held : StosWordAbort.State World} {events : List StosWordAbort.Event}
      {after : InputControl.State World}
      (initial : Started platform source fetch began)
      (history : StosWordAbort.Steps platform began events held)
      (exported : StosWordAbort.Export held after) :
      AbortToInput platform source fetch events after



/-- The REP adapter is a genuine instance of the unchanged typed primitive
Start, with exactly its current bus/world/inputs. -/
theorem repeat_adapter_is_primitive_start {World : Type}
    {before : RepeatControl.State World} {after : StosWordAbort.State World}
    (started : FromRepeat before after) :
    StosWordAbort.Start before.bus before.world before.inputs after := by
  cases started
  apply StosWordAbort.Start.typed <;> assumption

theorem decoded_bus_is_actual_begin {World : Type} (before : BusControl.State)
    (consumed : Machine) (readWorld : World) (raw : RawPrefixes) :
    decodedBus before consumed raw =
      (ExecutionPhases.begin { before with machine := consumed } readWorld raw).bus := rfl

theorem decoded_keeps_prior_arbitration (before : BusControl.State) (consumed : Machine)
    (raw : RawPrefixes) :
    (decodedBus before consumed raw).cycleActive = before.cycleActive ∧
    (decodedBus before consumed raw).acknowledge = before.acknowledge ∧
    (decodedBus before consumed raw).pendingRequest0 = before.pendingRequest0 ∧
    (decodedBus before consumed raw).pendingRequest1 = before.pendingRequest1 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem decoded_keeps_actual_arch_world_inputs {World : Type}
    (before : InputControl.State World) (consumed : Machine) (readWorld : World) (raw : RawPrefixes) :
    (decodedState before consumed readWorld raw).original = consumed.arch ∧
    (decodedState before consumed readWorld raw).frame.world = readWorld ∧
    (decodedState before consumed readWorld raw).inputs = before.inputs := ⟨rfl, rfl, rfl⟩

theorem decoded_prefix_lock (before : BusControl.State) (consumed : Machine)
    (raw : RawPrefixes) (present : ExecutionData.hasLock raw = true) :
    (decodedBus before consumed raw).machine.locked = true := by
  exact ExecutionData.prefix_lock_active consumed raw present

theorem append_actual_reset {World : Type} {platform : OperandBus.Platform World}
    {before middle : StosWordAbort.State World} {events : List StosWordAbort.Event}
    (history : StosWordAbort.Steps platform before events middle) (inputs : Inputs)
    (high : inputs.reset = true) :
    StosWordAbort.Steps platform before (events ++ [.reset inputs])
      (StosWordAbort.resetHeld middle inputs) := by
  induction history with
  | refl state =>
      exact StosWordAbort.Steps.next
        (StosWordAbort.Step.reset state inputs high) (StosWordAbort.Steps.refl _)
  | next step rest ih => exact StosWordAbort.Steps.next step ih

def resetOutput {World : Type} (middle : StosWordAbort.State World) (inputs : Inputs) :
    InputControl.State World :=
  InputControl.resetHeld (StosWordAbort.asInput (StosWordAbort.resetHeld middle inputs)) inputs

/-- A legal decoded/REP start, any actually executed finite prefix, one
actual high RESET event, and actual held-state export form a concrete run.
No successful future write/StringAction is assumed. -/
theorem lawful_prefix_reset_export {World : Type} (platform : OperandBus.Platform World)
    (source : Source World) (fetch : List PrefetchBus.Event)
    (began middle : StosWordAbort.State World) (events : List StosWordAbort.Event)
    (initial : Started platform source fetch began)
    (history : StosWordAbort.Steps platform began events middle)
    (inputs : Inputs) (high : inputs.reset = true) :
    AbortToInput platform source fetch (events ++ [.reset inputs]) (resetOutput middle inputs) := by
  apply AbortToInput.actual initial (append_actual_reset history inputs high)
  apply StosWordAbort.Export.held (StosWordAbort.resetHeld middle inputs)
  · rfl
  · exact high

theorem reset_output_has_held_marker {World : Type}
    (middle : StosWordAbort.State World) (inputs : Inputs) :
    (resetOutput middle inputs).previousReset = true ∧
    (resetOutput middle inputs).bus.machine.mode = .resetHeld := ⟨rfl, rfl⟩

/- STOSW only. Full provenance of a live REP context remains supplied by its
actual RepeatControl/RunControl history. Other ISA families, successful STOSW
completion/retirement correspondence, fetch/parse pin histories, RESET inside
uncompleted T1/Tw, and physical INTA/microclock refinement remain OPEN. -/

end StosWordDispatch
end SectorLisp.Intel8086

#print axioms SectorLisp.Intel8086.StosWordDispatch.decoded_keeps_prior_arbitration
#print axioms SectorLisp.Intel8086.StosWordDispatch.decoded_keeps_actual_arch_world_inputs
#print axioms SectorLisp.Intel8086.StosWordDispatch.decoded_prefix_lock
#print axioms SectorLisp.Intel8086.StosWordDispatch.append_actual_reset
#print axioms SectorLisp.Intel8086.StosWordDispatch.lawful_prefix_reset_export
#print axioms SectorLisp.Intel8086.StosWordDispatch.reset_output_has_held_marker

#print axioms SectorLisp.Intel8086.StosWordDispatch.decoded_bus_is_actual_begin

#print axioms SectorLisp.Intel8086.StosWordDispatch.repeat_adapter_is_primitive_start
