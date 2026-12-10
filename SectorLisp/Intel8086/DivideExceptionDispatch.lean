import SectorLisp.Intel8086.DivideExceptionExecution
import SectorLisp.Intel8086.RequestEpochInput

namespace SectorLisp.Intel8086
namespace DivideExceptionDispatch

/-- Global boundary metadata must survive instruction boundaries. The
current Inputs may still describe an already-consumed pulse after grant;
therefore awaiting cannot be reset to true at every new instruction. Global
execution must begin from initial and compose actual token transitions. -/
structure Boundary (World : Type) where
  input : InputControl.State World
  awaiting : Bool

def initial {World : Type} (state : InputControl.State World) : Boundary World := ⟨state, true⟩

def beginData {World : Type} (before : Boundary World) (consumed : Machine)
    (readWorld : World) (raw : RawPrefixes) : RequestEpochInput.State World :=
  { frame := ExecutionPhases.begin { before.input.bus with machine := consumed } readWorld raw
    inputs := before.input.inputs
    awaiting := before.awaiting }

/-- Retirement uses ACTUAL dataEnd machine/pending/owner, not the old
consumed machine. Only the documented exception image and named original
next-IP policy replace its architectural image. The exact final inputs,
World, arbitration state and consumed-observation token are carried out. -/
def retireFault {World : Type} (sampling : Retirement.TrapSampling)
    (kind : DivideExceptionExecution.Kind) (width : Width) (source : Operand width)
    (before : Boundary World) (dataEnd : RequestEpochInput.State World)
    (length : Nat) (image : ArchitecturalState) : Boundary World :=
  let retiredMachine : Machine :=
    Retirement.finishData
      (.multiplyDivide (DivideExceptionExecution.operation kind) width source)
      before.input.bus.machine
      { dataEnd.frame.bus.machine with
        arch := { image with ip := before.input.bus.machine.arch.ip + BitVec.ofNat 16 length } }
      .divideError sampling
  { input := { before.input with
      bus := { dataEnd.frame.bus with machine := retiredMachine }
      world := dataEnd.frame.world
      inputs := dataEnd.inputs
      phase := .boundary }
    awaiting := dataEnd.awaiting }

/-- This is the actual exceptional instruction epoch, not an expected-after
premise. Parse, prefix context, exact exceptional OperandBus outcome and
observed request/control/response history agree on the same beat list and
final World. RESET-held or unfinished bus epochs cannot retire as a fault. -/
inductive FaultEpoch {World : Type} (platform : OperandBus.Platform World)
    (sampling : Retirement.TrapSampling) : Boundary World → List PrefetchBus.Event →
    List RequestEpochInput.Event → List BusAccess.Beat → Boundary World → Prop where
  | actual (before : Boundary World) (consumed : Machine) (readWorld : World)
      (parsed : ExecutionData.Parsed platform before.input.bus.machine consumed before.input.world readWorld)
      (kind : DivideExceptionExecution.Kind) (width : Width) (source : Operand width)
      (selected : Option Segment) (events : List RequestEpochInput.Event) (beats : List BusAccess.Beat)
      (dataEnd : RequestEpochInput.State World) (image : ArchitecturalState)
      (canOperate : InputControl.CanOperate before.input)
      (boundary : before.input.phase = .boundary)
      (running : before.input.bus.machine.mode = .running)
      (decision : InterruptControl.chooseBoundary before.input.bus.machine.arch.flags
        before.input.bus.machine.pending before.input.bus.machine.recognition before.input.inputs.intr = .executeNext)
      (idle : before.input.bus.cycleActive = false) (noAck : before.input.bus.acknowledge = none)
      (decoded : parsed.decoded.instruction = .multiplyDivide (DivideExceptionExecution.operation kind) width source)
      (context : ExecutionData.completedContext parsed.decoded.rawPrefixes = .ok selected)
      (history : RequestEpochInput.Steps platform
        (beginData before consumed readWorld parsed.decoded.rawPrefixes) events beats dataEnd)
      (exception : DivideExceptionExecution.DataExceptionOutcome platform selected
        (.multiplyDivide (DivideExceptionExecution.operation kind) width source)
        consumed.arch readWorld beats image dataEnd.frame.world)
      (finalRunning : dataEnd.frame.bus.machine.mode = .running)
      (finalLow : dataEnd.inputs.reset = false)
      (finalIdle : dataEnd.frame.bus.cycleActive = false) (finalNoAck : dataEnd.frame.bus.acknowledge = none) :
      FaultEpoch platform sampling before parsed.events events beats
        (retireFault sampling kind width source before dataEnd parsed.decoded.length image)

theorem fault_retirement_preserves_final_input_world_token {World : Type}
    (sampling : Retirement.TrapSampling) (kind : DivideExceptionExecution.Kind)
    (width : Width) (source : Operand width) (before : Boundary World)
    (dataEnd : RequestEpochInput.State World) (length : Nat) (image : ArchitecturalState) :
    (retireFault sampling kind width source before dataEnd length image).input.inputs = dataEnd.inputs ∧
    (retireFault sampling kind width source before dataEnd length image).input.world = dataEnd.frame.world ∧
    (retireFault sampling kind width source before dataEnd length image).awaiting = dataEnd.awaiting :=
  ⟨rfl, rfl, rfl⟩

theorem fault_retirement_preserves_actual_nmi {World : Type}
    (sampling : Retirement.TrapSampling) (kind : DivideExceptionExecution.Kind)
    (width : Width) (source : Operand width) (before : Boundary World)
    (dataEnd : RequestEpochInput.State World) (length : Nat) (image : ArchitecturalState) :
    (retireFault sampling kind width source before dataEnd length image).input.bus.machine.pending.nmi =
      dataEnd.frame.bus.machine.pending.nmi := by
  cases kind <;> rfl

theorem fault_retirement_preserves_bus_arbitration {World : Type}
    (sampling : Retirement.TrapSampling) (kind : DivideExceptionExecution.Kind)
    (width : Width) (source : Operand width) (before : Boundary World)
    (dataEnd : RequestEpochInput.State World) (length : Nat) (image : ArchitecturalState) :
    (retireFault sampling kind width source before dataEnd length image).input.bus.pendingRequest0 =
      dataEnd.frame.bus.pendingRequest0 ∧
    (retireFault sampling kind width source before dataEnd length image).input.bus.pendingRequest1 =
      dataEnd.frame.bus.pendingRequest1 ∧
    (retireFault sampling kind width source before dataEnd length image).input.bus.machine.busOwner =
      dataEnd.frame.bus.machine.busOwner := by
  cases kind <;> exact ⟨rfl, rfl, rfl⟩

theorem fault_retirement_has_type0 {World : Type} (sampling : Retirement.TrapSampling)
    (kind : DivideExceptionExecution.Kind) (width : Width) (source : Operand width)
    (before : Boundary World) (dataEnd : RequestEpochInput.State World)
    (length : Nat) (image : ArchitecturalState) :
    (retireFault sampling kind width source before dataEnd length image).input.bus.machine.pending.internal = some 0 := by
  cases kind <;> rfl

theorem fault_retirement_uses_original_next_ip {World : Type} (sampling : Retirement.TrapSampling)
    (kind : DivideExceptionExecution.Kind) (width : Width) (source : Operand width)
    (before : Boundary World) (dataEnd : RequestEpochInput.State World)
    (length : Nat) (image : ArchitecturalState) :
    (retireFault sampling kind width source before dataEnd length image).input.bus.machine.arch.ip =
      before.input.bus.machine.arch.ip + BitVec.ofNat 16 length := by
  cases kind <;> rfl

theorem fault_epoch_has_type0 {World : Type} {platform : OperandBus.Platform World}
    {sampling : Retirement.TrapSampling} {before after : Boundary World}
    {fetch : List PrefetchBus.Event} {events : List RequestEpochInput.Event} {beats : List BusAccess.Beat}
    (epoch : FaultEpoch platform sampling before fetch events beats after) :
    after.input.bus.machine.pending.internal = some 0 := by
  cases epoch
  exact fault_retirement_has_type0 _ _ _ _ _ _ _ _

def recognizedPrefix {World : Type} (before : Boundary World) : InterruptLifecycle.State World :=
  InterruptLifecycle.beginCause (InputControl.toLifecycle before.input .boundary)
    (.internal 0) before.input.bus.machine.arch.ip

def afterRecognition {World : Type} (before : Boundary World) : Boundary World :=
  ⟨InputControl.fromLifecycle before.input (recognizedPrefix before), before.awaiting⟩

/-- The additive exceptional boundary can use the existing dispatcher for
actual internal recognition. This event has no device writes, no INTA and
no successful-handler endpoint. Pending observations remain available for
the later entry-bus controller rather than being silently re-issued. -/
theorem recognize_type0_is_actual_input_step {World : Type}
    (environment : InterruptLifecycle.Environment World) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (before : Boundary World) (canOperate : InputControl.CanOperate before.input)
    (boundary : before.input.phase = .boundary) (running : before.input.bus.machine.mode = .running)
    (pending : before.input.bus.machine.pending.internal = some 0) :
    InputControl.Step environment profiles haltProfile waitProfile before.input
      (.interrupt (.recognized (.internal 0))) (afterRecognition before).input := by
  have decision := InterruptControl.internal_priority before.input.bus.machine.arch.flags
    before.input.bus.machine.pending before.input.bus.machine.recognition before.input.inputs.intr 0 pending
  have actual : InterruptLifecycle.Step environment (InputControl.toLifecycle before.input .boundary)
      (.recognized (.internal 0)) (recognizedPrefix before) :=
    InterruptLifecycle.Step.recognized (InputControl.toLifecycle before.input .boundary)
      (.internal 0) rfl running canOperate.1 decision
  exact InputControl.Step.interruptBoundary before.input (.recognized (.internal 0))
    (recognizedPrefix before) canOperate boundary actual (by intro impossible; cases impossible)

theorem recognition_carries_actual_world_inputs_token {World : Type} (before : Boundary World) :
    (afterRecognition before).input.world = before.input.world ∧
    (afterRecognition before).input.inputs = before.input.inputs ∧
    (afterRecognition before).awaiting = before.awaiting := ⟨rfl, rfl, rfl⟩

/- Global integration obligations: ordinary/REP/fetch/interrupt-entry paths
must carry this same observation token; legacy InputControl.State alone
cannot remember whether a last true REQUEST sample was already consumed.
FaultEpoch is additive, not the full canonical dispatcher replacement. All
global traces must start from initial or another actually reached Boundary.
Entry stack/vector beats must use actual InterruptBus/Lifecycle prefix plus
request-aware cycle control; the recognizedPrefix above is not handler-ready.
Legal undefined quotient/status choices and named1979 nextIP are inherited
from actual DivideExceptionExecution, never replaced by expected-after.
Physical pulse timing, unfinished T1/Tw and RESET during entry remain OPEN. -/

end DivideExceptionDispatch
end SectorLisp.Intel8086

#print axioms SectorLisp.Intel8086.DivideExceptionDispatch.fault_retirement_preserves_final_input_world_token
#print axioms SectorLisp.Intel8086.DivideExceptionDispatch.fault_retirement_preserves_actual_nmi
#print axioms SectorLisp.Intel8086.DivideExceptionDispatch.fault_retirement_preserves_bus_arbitration
#print axioms SectorLisp.Intel8086.DivideExceptionDispatch.fault_retirement_has_type0
#print axioms SectorLisp.Intel8086.DivideExceptionDispatch.fault_retirement_uses_original_next_ip
#print axioms SectorLisp.Intel8086.DivideExceptionDispatch.fault_epoch_has_type0
#print axioms SectorLisp.Intel8086.DivideExceptionDispatch.recognize_type0_is_actual_input_step
#print axioms SectorLisp.Intel8086.DivideExceptionDispatch.recognition_carries_actual_world_inputs_token
