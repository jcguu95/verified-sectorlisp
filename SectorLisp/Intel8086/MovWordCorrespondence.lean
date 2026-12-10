import SectorLisp.Intel8086.MovWordAbort
import SectorLisp.Intel8086.TransferBus

namespace SectorLisp.Intel8086
namespace MovWordCorrespondence

open MovWordAbort

def sourceValue (before : ArchitecturalState) : StoreSource → Word
  | .register register => before.regs register
  | .immediate immediate => immediate

theorem source_value_is_plan_value {World : Type} (state : MovWordAbort.State World) :
    sourceValue state.original state.source = MovWordAbort.value state := rfl

theorem actual_source_read {World : Type} (platform : OperandBus.Platform World)
    (before : ArchitecturalState) (selected : Option Segment) (source : StoreSource) (world : World) :
    TransferBus.SourceRead platform before selected source.asSource (sourceValue before source)
      world [] world := by
  cases source with
  | register register =>
      exact TransferBus.SourceRead.operand (width := .word) (.reg register) (before.regs register) world world []
        (OperandBus.Read.wordRegister register world)
  | immediate immediate => exact TransferBus.SourceRead.immediate (width := .word) immediate world

theorem source_form_is_legal (destination : EA16) (source : StoreSource) :
    TransferBus.LegalMov (Operand.mem destination : Operand .word) source.asSource := by
  cases source <;> exact True.intro

/-- The premise is an actual completed device write receipt over the exact
frozen address/value/world/beat list. It is not a TransferBus.Action answer
or an assumption that a future store succeeds. The output RAM is computed. -/
theorem actual_write_is_transfer {World : Type} (platform : OperandBus.Platform World)
    (before : ArchitecturalState) (destination : EA16) (selected : Option Segment)
    (source : StoreSource) (world finalWorld : World) (beats : List BusAccess.Beat)
    (response : BusAccess.WriteWord platform.bus world
      (.memory (operandAddress before selected destination)) (sourceValue before source) beats finalWorld) :
    TransferBus.Action platform selected (.mov .word (.mem destination) source.asSource)
      before world beats (OperandBus.refresh platform before finalWorld) finalWorld := by
  exact TransferBus.Action.mov .word before (.mem destination) source.asSource
    (sourceValue before source) world world finalWorld [] beats
    (OperandBus.refresh platform before finalWorld)
    (source_form_is_legal destination source) (actual_source_read platform before selected source world)
    (OperandBus.Write.wordMemory (operandAddress before selected destination)
      (sourceValue before source) world finalWorld beats response)

def responseBeats : List MovWordAbort.Event → List BusAccess.Beat
  | [] => []
  | .response beat :: events => beat :: responseBeats events
  | .sampled _ :: events | .control _ :: events | .reset _ :: events => responseBeats events

/-- Observed completion, exact observable beat trace and actual write receipt
are explicit evidence. Extracting the WriteWord receipt from the phased trace
alone is a separate inversion theorem, not silently assumed proved here. -/
structure CompletedWrite {World : Type} (platform : OperandBus.Platform World)
    (began final : MovWordAbort.State World) (events : List MovWordAbort.Event)
    (beats : List BusAccess.Beat) : Prop where
  completed : final.phase = .completed
  trace : responseBeats events = beats
  response : BusAccess.WriteWord platform.bus began.frame.world
    (MovWordAbort.target began) (MovWordAbort.value began) beats final.frame.world

def controlView (arch : ArchitecturalState) :=
  (arch.regs, arch.segments, arch.ip, arch.flags)

theorem step_keeps_control_fields {World : Type} {platform : OperandBus.Platform World}
    {before after : MovWordAbort.State World} {event : MovWordAbort.Event}
    (step : MovWordAbort.Step platform before event after) :
    controlView after.frame.bus.machine.arch = controlView before.frame.bus.machine.arch := by
  cases step
  all_goals first
    | rfl
    | have frame := BusControl.step_preserves_execution (by assumption)
      simpa only [MovWordAbort.afterResponse, ExecutionPhases.refreshed, OperandBus.refresh, controlView] using
        congrArg controlView frame.1

theorem prefix_keeps_control_fields {World : Type} {platform : OperandBus.Platform World}
    {before after : MovWordAbort.State World} {events : List MovWordAbort.Event}
    (history : MovWordAbort.Steps platform before events after) :
    controlView after.frame.bus.machine.arch = controlView before.frame.bus.machine.arch := by
  induction history with
  | refl state => rfl
  | next step rest ih => exact ih.trans (step_keeps_control_fields step)

/-- RAM projection is a concrete platform invariant, not a full expected CPU
endpoint. All other architectural fields are independently retained by Steps. -/
theorem arch_is_actual_refreshed_prestate {World : Type} (platform : OperandBus.Platform World)
    (before after : ArchitecturalState) (world : World)
    (control : controlView after = controlView before) (ram : after.memory = platform.ram world) :
    after = OperandBus.refresh platform before world := by
  cases before
  cases after
  simp only [controlView, Prod.mk.injEq] at control
  rcases control with ⟨registers, segments, ip, flags⟩
  simp_all [OperandBus.refresh]

/-- A real parsed start and actual complete prefix yield the existing MOV
data action. No Action postcondition is supplied as a premise. -/
theorem successful_prefix_transfer {World : Type} (platform : OperandBus.Platform World)
    (before : InputControl.State World) (fetch : List PrefetchBus.Event)
    (began final : MovWordAbort.State World) (events : List MovWordAbort.Event)
    (beats : List BusAccess.Beat) (initial : MovWordAbort.Start platform before fetch began)
    (history : MovWordAbort.Steps platform began events final)
    (receipt : CompletedWrite platform began final events beats)
    (ram : final.frame.bus.machine.arch.memory = platform.ram final.frame.world) :
    TransferBus.Action platform began.selected
      (.mov .word (.mem began.destination) began.source.asSource)
      began.original began.frame.world beats final.frame.bus.machine.arch final.frame.world := by
  have initialArch : began.frame.bus.machine.arch = began.original := by
    cases initial
    rfl
  have control := prefix_keeps_control_fields history
  rw [initialArch] at control
  have arch := arch_is_actual_refreshed_prestate platform began.original final.frame.bus.machine.arch
    final.frame.world control ram
  rw [arch]
  exact actual_write_is_transfer platform began.original began.destination began.selected began.source
    began.frame.world final.frame.world beats receipt.response

theorem successful_prefix_data_action {World : Type} (platform : OperandBus.Platform World)
    (profiles : ExecutionData.Profiles) (length : Nat)
    (before : InputControl.State World) (fetch : List PrefetchBus.Event)
    (began final : MovWordAbort.State World) (events : List MovWordAbort.Event)
    (beats : List BusAccess.Beat) (initial : MovWordAbort.Start platform before fetch began)
    (history : MovWordAbort.Steps platform began events final)
    (receipt : CompletedWrite platform began final events beats)
    (ram : final.frame.bus.machine.arch.memory = platform.ram final.frame.world) :
    ExecutionData.Action platform profiles began.selected length
      (.mov .word (.mem began.destination) began.source.asSource) began.original began.frame.world beats
      (ExecutionData.advance began.original final.frame.bus.machine.arch length) final.frame.world := by
  exact ExecutionData.Action.transfer _ _ _ _ _ _
    (successful_prefix_transfer platform before fetch began final events beats initial history receipt ram)

/-- Retire with length/instruction from the actual parse, original machine
for trap sampling, and actual completed data bus. This definition alone does
not claim the phased events have been mapped into InputControl.InstructionEpoch. -/
def retireParsed {World : Type} (platform : OperandBus.Platform World) (profiles : ExecutionData.Profiles)
    (before : InputControl.State World) (consumed : Machine) (readWorld : World)
    (parsed : ExecutionData.Parsed platform before.bus.machine consumed before.world readWorld)
    (final : MovWordAbort.State World) : ExecutionPhases.State World :=
  ExecutionPhases.retire profiles parsed.decoded.instruction before.bus.machine final.frame
    (ExecutionData.advance consumed.arch final.frame.bus.machine.arch parsed.decoded.length)

theorem parsed_retirement_releases_lock {World : Type} (platform : OperandBus.Platform World)
    (profiles : ExecutionData.Profiles) (before : InputControl.State World) (consumed : Machine)
    (readWorld : World) (parsed : ExecutionData.Parsed platform before.bus.machine consumed before.world readWorld)
    (final : MovWordAbort.State World) :
    (retireParsed platform profiles before consumed readWorld parsed final).bus.machine.locked = false := by
  exact ExecutionPhases.retirement_releases_lock profiles parsed.decoded.instruction before.bus.machine
    final.frame (ExecutionData.advance consumed.arch final.frame.bus.machine.arch parsed.decoded.length)


/-- Retirement is admitted only with an actual complete MOV prefix and
matching actual decode metadata, RESET low, no active bus cycle and no INTA.
The output is computed by the existing retirement function. -/
inductive ReadyRetirement {World : Type} (platform : OperandBus.Platform World)
    (profiles : ExecutionData.Profiles) :
    InputControl.State World → List PrefetchBus.Event → List MovWordAbort.Event →
      List BusAccess.Beat → ExecutionPhases.State World → Prop where
  | done (before : InputControl.State World) (consumed : Machine) (readWorld : World)
      (parsed : ExecutionData.Parsed platform before.bus.machine consumed before.world readWorld)
      (destination : EA16) (selected : Option Segment) (source : StoreSource)
      (began final : MovWordAbort.State World) (events : List MovWordAbort.Event) (beats : List BusAccess.Beat)
      (initial : MovWordAbort.Start platform before parsed.events began)
      (sameBegin : began = MovWordAbort.start
        (MovWordAbort.decodedBus before.bus consumed parsed.decoded.rawPrefixes) readWorld before.inputs
        destination selected source)
      (instruction : parsed.decoded.instruction = .mov .word (.mem destination) source.asSource)
      (context : ExecutionData.completedContext parsed.decoded.rawPrefixes = .ok selected)
      (history : MovWordAbort.Steps platform began events final)
      (receipt : CompletedWrite platform began final events beats)
      (ram : final.frame.bus.machine.arch.memory = platform.ram final.frame.world)
      (noReset : final.inputs.reset = false) (idle : final.frame.bus.cycleActive = false)
      (noAcknowledge : final.frame.bus.acknowledge = none) :
      ReadyRetirement platform profiles before parsed.events events beats
        (retireParsed platform profiles before consumed readWorld parsed final)

/- OPEN: derive CompletedWrite receipt/trace from the legal phased Steps,
prove RAM projection preservation, map actual event/input histories into
EpochInput.Steps and the full InputControl InstructionEpoch, derive the guarded ReadyRetirement relation from concrete full pipeline
execution and bind all mapped event/input metadata. Other families and unfinished T1/Tw remain OPEN. -/

end MovWordCorrespondence
end SectorLisp.Intel8086

#print axioms SectorLisp.Intel8086.MovWordCorrespondence.source_value_is_plan_value
#print axioms SectorLisp.Intel8086.MovWordCorrespondence.actual_source_read
#print axioms SectorLisp.Intel8086.MovWordCorrespondence.source_form_is_legal
#print axioms SectorLisp.Intel8086.MovWordCorrespondence.actual_write_is_transfer
#print axioms SectorLisp.Intel8086.MovWordCorrespondence.step_keeps_control_fields
#print axioms SectorLisp.Intel8086.MovWordCorrespondence.prefix_keeps_control_fields
#print axioms SectorLisp.Intel8086.MovWordCorrespondence.arch_is_actual_refreshed_prestate
#print axioms SectorLisp.Intel8086.MovWordCorrespondence.successful_prefix_transfer
#print axioms SectorLisp.Intel8086.MovWordCorrespondence.successful_prefix_data_action
#print axioms SectorLisp.Intel8086.MovWordCorrespondence.parsed_retirement_releases_lock
