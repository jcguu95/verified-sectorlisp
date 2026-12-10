import SectorLisp.Intel8086.FetchInstructionExecution

namespace SectorLisp.Intel8086
namespace WaitHaltFetchControl

/-- Begin WAIT from the actual decoded endpoint, never the pre-fetch TEST,
World, pending NMI, owner or observation token. This is the existing abstract
five-tick TEST model, not a full electrical-clock refinement. -/
def waitStarted {World : Type} (before : RequestRunControl.Ordinary World)
    (consumed : RequestObservation.State World) (decoded : Decoded) : RequestRunControl.Ordinary World :=
  let begun := ExecutionData.beginInstruction consumed.frame.bus.machine decoded.rawPrefixes
  let waitFrame := ResetWait.beginWait begun decoded.length
  let tested := if consumed.inputs.testReady then ResetWait.waitReady waitFrame else waitFrame
  let actualInput : InputControl.State World :=
    { before.input with
      bus := consumed.frame.bus
      world := consumed.frame.world
      inputs := consumed.inputs }
  let after := InputControl.fromWait actualInput tested consumed.inputs.testReady
  let returned : InputControl.State World :=
    { after with phase := .waitBoundary waitFrame.nextIP consumed.inputs.testReady }
  ⟨returned, consumed.awaiting⟩

/-- Specialized actual HLT execution: the parser tag is retained explicitly,
while the real data history and typed Action determine its result. No claimed
halted machine or caller-selected instruction can replace these premises. -/
inductive HaltExecute {World : Type} (platform : OperandBus.Platform World)
    (profiles : ExecutionData.Profiles) : RequestObservation.State World →
    List FetchDecodeStream.Event → List RequestEpochInput.Event →
    RequestObservation.State World → Prop where
  | actual (original consumed : RequestObservation.State World)
      (parsed : FetchDecodeStream.Parsed platform original consumed)
      (isHalt : parsed.decoded.instruction = .halt) (selected : Option Segment)
      (events : List RequestEpochInput.Event) (dataEnd : RequestEpochInput.State World)
      (arch : ArchitecturalState)
      (idle : original.frame.bus.cycleActive = false) (noAck : original.frame.bus.acknowledge = none)
      (consumedIdle : consumed.frame.bus.cycleActive = false)
      (consumedNoAck : consumed.frame.bus.acknowledge = none)
      (context : ExecutionData.completedContext parsed.decoded.rawPrefixes = .ok selected)
      (history : RequestEpochInput.Steps platform
        (FetchInstructionExecution.beginData consumed parsed.decoded.rawPrefixes) events [] dataEnd)
      (action : ExecutionData.Action platform profiles selected parsed.decoded.length .halt
        consumed.frame.bus.machine.arch consumed.frame.world [] arch dataEnd.frame.world)
      (low : dataEnd.inputs.reset = false) (running : dataEnd.frame.bus.machine.mode = .running)
      (finalIdle : dataEnd.frame.bus.cycleActive = false) (finalNoAck : dataEnd.frame.bus.acknowledge = none) :
      HaltExecute platform profiles original parsed.events events
        (FetchInstructionExecution.retired profiles .halt original dataEnd arch)

/-- These old controller rules are EU-only: they neither sample new inputs
nor create free request/response events. Device entry/INTA and old arbitration
rules are deliberately excluded; actual requests use the administrative rule. -/
def PureControl : InputControl.Event → Prop
  | .waitClock | .waitTested _ | .waitContinued | .haltWake => True
  | _ => False

inductive Event where
  | waitStarted (fetch : List FetchDecodeStream.Event)
  | halted (fetch : List FetchDecodeStream.Event) (events : List RequestEpochInput.Event)
  | administrative (event : RequestObservation.Event)
  | pureControl (event : InputControl.Event)

inductive Step {World : Type} (environment : InterruptLifecycle.Environment World)
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile) : RequestRunControl.Ordinary World →
    Event → RequestRunControl.Ordinary World → Prop where
  | waitStarted (before : RequestRunControl.Ordinary World) (consumed : RequestObservation.State World)
      (parsed : FetchDecodeStream.Parsed environment.platform (RequestRunControl.ordinaryView before) consumed)
      (queue : FetchInstructionExecution.QueueHistory environment.platform profiles
        (RequestRunControl.ordinaryView before))
      (canOperate : InputControl.CanOperate before.input) (boundary : before.input.phase = .boundary)
      (running : before.input.bus.machine.mode = .running)
      (decision : InterruptControl.chooseBoundary before.input.bus.machine.arch.flags
        before.input.bus.machine.pending before.input.bus.machine.recognition before.input.inputs.intr = .executeNext)
      (isWait : parsed.decoded.instruction = .wait) (selected : Option Segment)
      (context : ExecutionData.completedContext parsed.decoded.rawPrefixes = .ok selected)
      (low : consumed.inputs.reset = false) (consumedRunning : consumed.frame.bus.machine.mode = .running)
      (idle : consumed.frame.bus.cycleActive = false) (noAck : consumed.frame.bus.acknowledge = none) :
      Step environment profiles haltProfile waitProfile before (.waitStarted parsed.events)
        (waitStarted before consumed parsed.decoded)
  | halted (before : RequestRunControl.Ordinary World) (after : RequestObservation.State World)
      (fetch : List FetchDecodeStream.Event) (events : List RequestEpochInput.Event)
      (queue : FetchInstructionExecution.QueueHistory environment.platform profiles
        (RequestRunControl.ordinaryView before))
      (canOperate : InputControl.CanOperate before.input) (boundary : before.input.phase = .boundary)
      (running : before.input.bus.machine.mode = .running)
      (decision : InterruptControl.chooseBoundary before.input.bus.machine.arch.flags
        before.input.bus.machine.pending before.input.bus.machine.recognition before.input.inputs.intr = .executeNext)
      (actual : HaltExecute environment.platform profiles (RequestRunControl.ordinaryView before) fetch events after) :
      Step environment profiles haltProfile waitProfile before (.halted fetch events)
        (FetchInstructionExecution.returnedInput before after)
  | administrative (before : RequestRunControl.Ordinary World) (after : RequestObservation.State World)
      (event : RequestObservation.Event) (allowed : RequestRunControl.Administrative event)
      (canOperate : InputControl.CanOperate before.input)
      (actual : RequestObservation.Step (RequestRunControl.ordinaryView before) event after) :
      Step environment profiles haltProfile waitProfile before (.administrative event)
        (RequestRunControl.afterOrdinaryObservation before after)
  | pureControl (before : RequestRunControl.Ordinary World) (after : InputControl.State World)
      (event : InputControl.Event) (allowed : PureControl event)
      (actual : InputControl.Step environment profiles haltProfile waitProfile before.input event after) :
      Step environment profiles haltProfile waitProfile before (.pureControl event) ⟨after, before.awaiting⟩

theorem wait_start_keeps_actual_world_inputs_token {World : Type}
    (before : RequestRunControl.Ordinary World) (consumed : RequestObservation.State World) (decoded : Decoded) :
    (waitStarted before consumed decoded).input.world = consumed.frame.world ∧
    (waitStarted before consumed decoded).input.inputs = consumed.inputs ∧
    (waitStarted before consumed decoded).awaiting = consumed.awaiting := ⟨rfl, rfl, rfl⟩

theorem wait_start_keeps_pending_owner_requests {World : Type}
    (before : RequestRunControl.Ordinary World) (consumed : RequestObservation.State World) (decoded : Decoded) :
    (waitStarted before consumed decoded).input.bus.machine.pending = consumed.frame.bus.machine.pending ∧
    (waitStarted before consumed decoded).input.bus.machine.busOwner = consumed.frame.bus.machine.busOwner ∧
    (waitStarted before consumed decoded).input.bus.pendingRequest0 = consumed.frame.bus.pendingRequest0 ∧
    (waitStarted before consumed decoded).input.bus.pendingRequest1 = consumed.frame.bus.pendingRequest1 := by
  simp only [waitStarted, InputControl.fromWait, ResetWait.beginWait, ResetWait.waitReady,
    ExecutionData.beginInstruction]
  split <;> simp

theorem halt_retirement_is_halted {World : Type} (profiles : ExecutionData.Profiles)
    (original : RequestObservation.State World) (dataEnd : RequestEpochInput.State World)
    (arch : ArchitecturalState) :
    (FetchInstructionExecution.retired profiles .halt original dataEnd arch).frame.bus.machine.mode = .halted := rfl

theorem halt_retirement_keeps_action_flags {World : Type} (profiles : ExecutionData.Profiles)
    (original : RequestObservation.State World) (dataEnd : RequestEpochInput.State World)
    (arch : ArchitecturalState) :
    (FetchInstructionExecution.retired profiles .halt original dataEnd arch).frame.bus.machine.arch.flags = arch.flags := rfl

theorem ready_wait_uses_next_ip (profile : InputControl.WaitResumeProfile) (machine : Machine) (nextIP : Word) :
    (InputControl.waitRecognitionMachine profile machine nextIP true).arch.ip = nextIP := rfl

/- OPEN: full clock/TEST electrical refinement; exact TF/WAIT sampling and
source-nonunique interrupted WAIT saved IP/HLT TF profiles; queue provenance
through WAIT completion/HLT wake/interrupt/IRET/RESET; request-aware interrupt
entry and INTA clock starts; compositional global priority and every dispatcher
family. Administrative request handling has NO mode.running premise, so HOLD
and RQGT may be acknowledged while WAIT/HLT idle. RESET remains the existing
unblocked RequestResetControl path, not a new pulse-debt gate here. -/
end WaitHaltFetchControl
end SectorLisp.Intel8086

#print axioms SectorLisp.Intel8086.WaitHaltFetchControl.wait_start_keeps_actual_world_inputs_token
#print axioms SectorLisp.Intel8086.WaitHaltFetchControl.wait_start_keeps_pending_owner_requests
#print axioms SectorLisp.Intel8086.WaitHaltFetchControl.halt_retirement_is_halted
#print axioms SectorLisp.Intel8086.WaitHaltFetchControl.halt_retirement_keeps_action_flags
#print axioms SectorLisp.Intel8086.WaitHaltFetchControl.ready_wait_uses_next_ip
