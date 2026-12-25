import SectorLisp.Intel8086.State

namespace SectorLisp.Intel8086
namespace InterruptControl

inductive Cause where
  | internal (vector : Byte)
  | nonMaskable
  | maskable (vector : Byte)
  | singleStep
  deriving DecidableEq, Repr

def Cause.vector : Cause → Byte
  | .internal vector => vector
  | .nonMaskable => BitVec.ofNat 8 2
  | .maskable vector => vector
  | .singleStep => BitVec.ofNat 8 1

/-- An INTR request starts acknowledge cycles; its vector is not guessed
from an application result and is supplied by the second INTA bus cycle. -/
inductive BoundaryDecision where
  | executeNext
  | acknowledge
  | enter (cause : Cause)
  deriving DecidableEq, Repr

/-- Instruction-boundary priority from Intel1979 printed2-23..26.
Deferred recognition is an explicit controller input. Prefix/segment/STI/
IRET retirement rules must establish it; this selector alone does not do so. -/
def chooseBoundary (flags : Flags) (pending : PendingInterrupts)
    (window : InterruptWindow) (intr : Bool) : BoundaryDecision :=
  match pending.internal with
  | some vector => .enter (.internal vector)
  | none =>
      if pending.nmi && !window.externalDeferred then .enter .nonMaskable
      else if intr && flags.interrupt && !window.externalDeferred && !window.maskableDeferred
        then .acknowledge
      else if pending.singleStep && !window.singleStepDeferred then .enter .singleStep
      else .executeNext

/-- NMI is edge-triggered and latched; INTR remains the current level input.
This operation does not fabricate an interrupt type or execute an instruction. -/
def latchNmi (previous current pending : Bool) : Bool :=
  pending || (!previous && current)

/-- Continuation after a software/external interrupt entry, as shown by
Figure2-29 and printed2-28: pendingNMI wins; otherwise savedTF may force a
type1 entry before the first handler instruction. Entry/IRET nesting and the
single-step entry's own case are separate transition obligations. -/
def afterNonTrapEntry (savedTrap pendingNmi : Bool) : BoundaryDecision :=
  if pendingNmi then .enter .nonMaskable
  else if savedTrap then .enter .singleStep
  else .executeNext

inductive AcknowledgePhase where
  | first | second
  deriving DecidableEq, Repr

inductive AcknowledgeEvent where
  | first
  | second (vector : Byte)
  deriving DecidableEq, Repr

inductive AcknowledgeStep : AcknowledgePhase → AcknowledgeEvent →
    Option AcknowledgePhase → Option Cause → Prop where
  | first : AcknowledgeStep .first .first (some .second) none
  | second (vector : Byte) :
      AcknowledgeStep .second (.second vector) none (some (.maskable vector))

theorem internal_priority (flags : Flags) (pending : PendingInterrupts)
    (window : InterruptWindow) (intr : Bool) (vector : Byte)
    (internal : pending.internal = some vector) :
    chooseBoundary flags pending window intr = .enter (.internal vector) := by
  simp [chooseBoundary, internal]

theorem nmi_priority (flags : Flags) (pending : PendingInterrupts)
    (window : InterruptWindow) (intr : Bool)
    (noInternal : pending.internal = none) (nmi : pending.nmi = true)
    (enabled : window.externalDeferred = false) :
    chooseBoundary flags pending window intr = .enter .nonMaskable := by
  simp [chooseBoundary, noInternal, nmi, enabled]

theorem masked_intr_does_not_acknowledge (flags : Flags) (pending : PendingInterrupts)
    (window : InterruptWindow) (masked : flags.interrupt = false) :
    chooseBoundary flags pending window true ≠ .acknowledge := by
  cases internal : pending.internal with
  | some vector => simp [chooseBoundary, internal]
  | none =>
      cases nmi : pending.nmi <;>
        cases deferred : window.externalDeferred <;>
        cases trap : pending.singleStep <;>
        cases trapDeferred : window.singleStepDeferred <;>
        simp [chooseBoundary, internal, masked, nmi, deferred, trap, trapDeferred]

theorem held_nmi_not_new (pending : Bool) : latchNmi true true pending = pending := by
  cases pending <;> rfl

theorem rising_nmi_latched (pending : Bool) : latchNmi false true pending = true := by
  cases pending <;> rfl

theorem saved_trap_before_handler : afterNonTrapEntry true false = .enter .singleStep := rfl

end InterruptControl
end SectorLisp.Intel8086

#print axioms SectorLisp.Intel8086.InterruptControl.internal_priority
#print axioms SectorLisp.Intel8086.InterruptControl.nmi_priority
#print axioms SectorLisp.Intel8086.InterruptControl.masked_intr_does_not_acknowledge
#print axioms SectorLisp.Intel8086.InterruptControl.held_nmi_not_new
#print axioms SectorLisp.Intel8086.InterruptControl.rising_nmi_latched
#print axioms SectorLisp.Intel8086.InterruptControl.saved_trap_before_handler
