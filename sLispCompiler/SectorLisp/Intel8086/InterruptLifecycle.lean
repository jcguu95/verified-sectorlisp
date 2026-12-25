import SectorLisp.Intel8086.InterruptBus
import SectorLisp.Intel8086.PrefetchQueue

namespace SectorLisp.Intel8086
namespace InterruptLifecycle

/-- This source-only traversal connects the resolved parts of Figure2-29.
The late-entry-NMI/outer-TEMP ambiguity is NOT closed: literalTraversal uses
the diagram's reassignment on each new entry and invents no trap-debt stack.
It is an explicitly named source profile, not the complete canonical CPU.
Reset, full ISA retirement, bus arbitration and clock binding remain open. -/
inductive SourceProfile where
  | literalTraversal
  deriving DecidableEq, Repr

def profile : SourceProfile := .literalTraversal

/-- Acknowledge responses are actual device-world effects. The second cycle
supplies its byte; no Lisp result, desired vector or handler address appears
in this interface. The bus controller must realize the two physical cycles. -/
structure Environment (World : Type) where
  platform : OperandBus.Platform World
  firstAcknowledge : World → World → Prop
  secondAcknowledge : World → Byte → World → Prop

inductive Phase (World : Type) where
  | boundary
  | acknowledgeFirst (returnOffset : Word)
  | acknowledgeSecond (returnOffset : Word)
  | entering (cause : InterruptControl.Cause) (frame : InterruptBus.Frame World)
  | beforeHandler (cause : InterruptControl.Cause) (savedTrap : Bool)
  | ready

structure State (World : Type) where
  machine : Machine
  world : World
  inputs : Inputs
  phase : Phase World

def atBoundary {World : Type} (machine : Machine) (world : World) (inputs : Inputs) : State World :=
  { machine := machine, world := world, inputs := inputs, phase := .boundary }

def sample {World : Type} (state : State World) (inputs : Inputs) : State World :=
  { state with
    inputs := inputs
    machine :=
      { state.machine with
        pending :=
          { state.machine.pending with
            nmi := InterruptControl.latchNmi state.machine.previousNmiLevel
              inputs.nmi state.machine.pending.nmi }
        previousNmiLevel := inputs.nmi } }

def consumeCause (machine : Machine) (cause : InterruptControl.Cause) : Machine :=
  let pending := match cause with
    | .internal _ => { machine.pending with internal := none }
    | .nonMaskable => { machine.pending with nmi := false }
    | _ => machine.pending
  { machine with
    mode := .running
    pending := { pending with singleStep := false }
    recognition := ⟨false, false, false⟩
    locked := false }

def beginCause {World : Type} (state : State World) (cause : InterruptControl.Cause)
    (returnOffset : Word) : State World :=
  { state with
    machine := consumeCause state.machine cause
    phase := .entering cause (InterruptBus.start state.machine.arch state.world cause returnOffset) }

def beginAcknowledge {World : Type} (state : State World) : State World :=
  { state with
    machine :=
      { state.machine with
        mode := .running
        locked := state.machine.configuration == .maximum }
    phase := .acknowledgeFirst state.machine.arch.ip }

def afterFirstAcknowledge {World : Type} (environment : Environment World)
    (state : State World) (returnOffset : Word) (world : World) : State World :=
  { state with
    machine :=
      { state.machine with arch := OperandBus.refresh environment.platform state.machine.arch world }
    world := world
    phase := .acknowledgeSecond returnOffset }

def afterSecondAcknowledge {World : Type} (environment : Environment World)
    (state : State World) (returnOffset : Word) (vector : Byte) (world : World) : State World :=
  let refreshed : State World :=
    { state with
      machine :=
        { state.machine with arch := OperandBus.refresh environment.platform state.machine.arch world }
      world := world }
  beginCause refreshed (.maskable vector) returnOffset

def advanceEntry {World : Type} (state : State World) (cause : InterruptControl.Cause)
    (frame : InterruptBus.Frame World) : State World :=
  { state with
    machine := { state.machine with arch := frame.arch }
    world := frame.world
    phase := .entering cause frame }

def finishEntry {World : Type} (state : State World) (cause : InterruptControl.Cause)
    (frame : InterruptBus.Frame World) : State World :=
  { state with
    machine := Prefetch.reinitialize { state.machine with arch := frame.arch }
    world := frame.world
    phase := .beforeHandler cause frame.context.originalFlags.trap }

def checkpoint (cause : InterruptControl.Cause) (savedTrap pendingNmi : Bool) :
    InterruptControl.BoundaryDecision :=
  match cause with
  | .singleStep => InterruptControl.afterNonTrapEntry false pendingNmi
  | _ => InterruptControl.afterNonTrapEntry savedTrap pendingNmi

def ready {World : Type} (state : State World) : State World := { state with phase := .ready }

def CanUseBeats (machine : Machine) (beats : List BusAccess.Beat) : Prop :=
  beats = [] ∨ machine.busOwner = .cpu

inductive Event where
  | sampled
  | recognized (cause : InterruptControl.Cause)
  | acknowledgeStarted
  | firstAcknowledged
  | secondAcknowledged (vector : Byte)
  | entryBeats (beats : List BusAccess.Beat)
  | entryCompleted
  | handlerReady

inductive Step {World : Type} (environment : Environment World) :
    State World → Event → State World → Prop where
  | sampled (state : State World) (inputs : Inputs) :
      Step environment state .sampled (sample state inputs)
  | recognized (state : State World) (cause : InterruptControl.Cause)
      (phase : state.phase = .boundary) (running : state.machine.mode = .running)
      (noReset : state.inputs.reset = false)
      (decision : InterruptControl.chooseBoundary state.machine.arch.flags
        state.machine.pending state.machine.recognition state.inputs.intr = .enter cause) :
      Step environment state (.recognized cause) (beginCause state cause state.machine.arch.ip)
  | acknowledgeStarted (state : State World) (phase : state.phase = .boundary)
      (running : state.machine.mode = .running) (noReset : state.inputs.reset = false)
      (ownsBus : state.machine.busOwner = .cpu)
      (decision : InterruptControl.chooseBoundary state.machine.arch.flags
        state.machine.pending state.machine.recognition state.inputs.intr = .acknowledge) :
      Step environment state .acknowledgeStarted (beginAcknowledge state)
  | firstAcknowledged (state : State World) (returnOffset : Word) (world : World)
      (phase : state.phase = .acknowledgeFirst returnOffset)
      (noReset : state.inputs.reset = false) (ownsBus : state.machine.busOwner = .cpu)
      (response : environment.firstAcknowledge state.world world) :
      Step environment state .firstAcknowledged
        (afterFirstAcknowledge environment state returnOffset world)
  | secondAcknowledged (state : State World) (returnOffset : Word) (vector : Byte) (world : World)
      (phase : state.phase = .acknowledgeSecond returnOffset)
      (noReset : state.inputs.reset = false) (ownsBus : state.machine.busOwner = .cpu)
      (response : environment.secondAcknowledge state.world vector world) :
      Step environment state (.secondAcknowledged vector)
        (afterSecondAcknowledge environment state returnOffset vector world)
  | entryBeats (state : State World) (cause : InterruptControl.Cause)
      (before after : InterruptBus.Frame World) (beats : List BusAccess.Beat)
      (phase : state.phase = .entering cause before) (noReset : state.inputs.reset = false)
      (access : CanUseBeats state.machine beats)
      (execution : InterruptBus.Step environment.platform before beats after) :
      Step environment state (.entryBeats beats) (advanceEntry state cause after)
  | entryCompleted (state : State World) (cause : InterruptControl.Cause)
      (frame : InterruptBus.Frame World) (phase : state.phase = .entering cause frame)
      (noReset : state.inputs.reset = false) (finished : frame.phase = .completed) :
      Step environment state .entryCompleted (finishEntry state cause frame)
  | nestedRecognized (state : State World) (cause nested : InterruptControl.Cause)
      (savedTrap : Bool) (phase : state.phase = .beforeHandler cause savedTrap)
      (noReset : state.inputs.reset = false)
      (decision : checkpoint cause savedTrap state.machine.pending.nmi = .enter nested) :
      Step environment state (.recognized nested) (beginCause state nested state.machine.arch.ip)
  | handlerReady (state : State World) (cause : InterruptControl.Cause) (savedTrap : Bool)
      (phase : state.phase = .beforeHandler cause savedTrap) (noReset : state.inputs.reset = false)
      (decision : checkpoint cause savedTrap state.machine.pending.nmi = .executeNext) :
      Step environment state .handlerReady (ready state)
  | sequentialReady (state : State World) (phase : state.phase = .boundary)
      (running : state.machine.mode = .running) (noReset : state.inputs.reset = false)
      (decision : InterruptControl.chooseBoundary state.machine.arch.flags
        state.machine.pending state.machine.recognition state.inputs.intr = .executeNext) :
      Step environment state .handlerReady (ready state)

theorem sample_preserves_arch {World : Type} (state : State World) (inputs : Inputs) :
    (sample state inputs).machine.arch = state.machine.arch := rfl

theorem nmi_consumed_at_recognition (machine : Machine) :
    (consumeCause machine .nonMaskable).pending.nmi = false := rfl

theorem second_ack_uses_actual_vector {World : Type} (environment : Environment World)
    (state : State World) (returnOffset : Word) (vector : Byte) (world : World) :
    ∃ frame, (afterSecondAcknowledge environment state returnOffset vector world).phase =
      .entering (.maskable vector) frame := ⟨_, rfl⟩

theorem entry_reinitializes_queue {World : Type} (state : State World)
    (cause : InterruptControl.Cause) (frame : InterruptBus.Frame World) :
    (finishEntry state cause frame).machine.prefetch.bytes = [] := rfl

theorem no_recursive_trap_entry : checkpoint .singleStep true false = .executeNext := rfl

theorem trap_precedes_first_nontrap_handler (vector : Byte) :
    checkpoint (.internal vector) true false = .enter .singleStep := rfl

end InterruptLifecycle
end SectorLisp.Intel8086

#print axioms SectorLisp.Intel8086.InterruptLifecycle.sample_preserves_arch
#print axioms SectorLisp.Intel8086.InterruptLifecycle.nmi_consumed_at_recognition
#print axioms SectorLisp.Intel8086.InterruptLifecycle.second_ack_uses_actual_vector
#print axioms SectorLisp.Intel8086.InterruptLifecycle.entry_reinitializes_queue
#print axioms SectorLisp.Intel8086.InterruptLifecycle.no_recursive_trap_entry
#print axioms SectorLisp.Intel8086.InterruptLifecycle.trap_precedes_first_nontrap_handler
