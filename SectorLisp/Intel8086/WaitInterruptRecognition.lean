import SectorLisp.Intel8086.WaitHaltFetchControl

namespace SectorLisp.Intel8086
namespace WaitInterruptRecognition

/-- Actual WAIT primitive-boundary machine with the documented/nonunique
saved-IP profile. Current pending requests, flags, inputs and World are used;
no supplied handler endpoint or arbitrary return IP is accepted. -/
def readyForRecognition {World : Type} (before : RequestRunControl.Ordinary World)
    (profile : InputControl.WaitResumeProfile) (nextIP : Word) (testReady : Bool) :
    InterruptLifecycle.State World :=
  { (InputControl.toLifecycle before.input .boundary) with
    machine := InputControl.waitRecognitionMachine profile before.input.bus.machine nextIP testReady }

def recognized {World : Type} (before : RequestRunControl.Ordinary World)
    (profile : InputControl.WaitResumeProfile) (nextIP : Word) (testReady : Bool)
    (cause : InterruptControl.Cause) : RequestRunControl.Ordinary World :=
  let current := readyForRecognition before profile nextIP testReady
  let after := InterruptLifecycle.beginCause current cause current.machine.arch.ip
  ⟨InputControl.fromLifecycle before.input after, before.awaiting⟩

def acknowledgeStarted {World : Type} (before : RequestRunControl.Ordinary World)
    (profile : InputControl.WaitResumeProfile) (nextIP : Word) (testReady : Bool) :
    RequestRunControl.Ordinary World :=
  let after := InterruptLifecycle.beginAcknowledge (readyForRecognition before profile nextIP testReady)
  ⟨InputControl.fromLifecycle before.input after, before.awaiting⟩

inductive Event where
  | recognized (cause : InterruptControl.Cause)
  | acknowledgeStarted

/-- Only recognition and the existing logical first-INTA interlock start.
No INTA response, stack write or handler execution is asserted by this rule.
The maskable start additionally requires the current consumed observation,
actual bus controller start, and no pending ownership grant. This guard is
not imposed on EU-only WAIT ticks or register execution. -/
inductive Step {World : Type} (environment : InterruptLifecycle.Environment World)
    (profile : InputControl.WaitResumeProfile) : RequestRunControl.Ordinary World →
    Event → RequestRunControl.Ordinary World → Prop where
  | recognized (before : RequestRunControl.Ordinary World) (nextIP : Word) (testReady : Bool)
      (cause : InterruptControl.Cause)
      (canOperate : InputControl.CanOperate before.input)
      (phase : before.input.phase = .waitBoundary nextIP testReady)
      (actual : InterruptLifecycle.Step environment (readyForRecognition before profile nextIP testReady)
        (.recognized cause)
        (InterruptLifecycle.beginCause (readyForRecognition before profile nextIP testReady) cause
          (readyForRecognition before profile nextIP testReady).machine.arch.ip)) :
      Step environment profile before (.recognized cause) (recognized before profile nextIP testReady cause)
  | acknowledgeStarted (before : RequestRunControl.Ordinary World) (nextIP : Word) (testReady : Bool)
      (startedBus : BusControl.State)
      (canOperate : InputControl.CanOperate before.input)
      (phase : before.input.phase = .waitBoundary nextIP testReady)
      (consumed : before.awaiting = false) (idle : before.input.bus.cycleActive = false)
      (noGrant : BusControl.grantDecision before.input.bus before.input.inputs.hold = none)
      (actualBus : BusControl.Step before.input.bus before.input.inputs.hold
        .acknowledgeStarted startedBus none)
      (actual : InterruptLifecycle.Step environment (readyForRecognition before profile nextIP testReady)
        .acknowledgeStarted
        (InterruptLifecycle.beginAcknowledge (readyForRecognition before profile nextIP testReady))) :
      Step environment profile before .acknowledgeStarted (acknowledgeStarted before profile nextIP testReady)

theorem recognition_keeps_world_inputs_token {World : Type}
    (before : RequestRunControl.Ordinary World) (profile : InputControl.WaitResumeProfile)
    (nextIP : Word) (testReady : Bool) (cause : InterruptControl.Cause) :
    (recognized before profile nextIP testReady cause).input.world = before.input.world ∧
    (recognized before profile nextIP testReady cause).input.inputs = before.input.inputs ∧
    (recognized before profile nextIP testReady cause).awaiting = before.awaiting := ⟨rfl, rfl, rfl⟩

theorem acknowledgment_keeps_world_inputs_token {World : Type}
    (before : RequestRunControl.Ordinary World) (profile : InputControl.WaitResumeProfile)
    (nextIP : Word) (testReady : Bool) :
    (acknowledgeStarted before profile nextIP testReady).input.world = before.input.world ∧
    (acknowledgeStarted before profile nextIP testReady).input.inputs = before.input.inputs ∧
    (acknowledgeStarted before profile nextIP testReady).awaiting = before.awaiting := ⟨rfl, rfl, rfl⟩

/- OPEN: request-aware actual two-INTA responses, stack/vector partial-prefix
entry and handler-ready composition; full physical clock and grant/INTA
waveforms; canonical global dispatch and queue provenance after entry. RESET
uses existing separate unblocked RequestResetControl, not these low-only rules. -/
end WaitInterruptRecognition
end SectorLisp.Intel8086

#print axioms SectorLisp.Intel8086.WaitInterruptRecognition.recognition_keeps_world_inputs_token
#print axioms SectorLisp.Intel8086.WaitInterruptRecognition.acknowledgment_keeps_world_inputs_token
