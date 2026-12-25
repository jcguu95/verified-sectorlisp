import SectorLisp.Intel8086.State

namespace SectorLisp.Intel8086
namespace ResetWait

/-- Intel1979 printed2-29. Only a falling edge after reset-held operation
completes RESET. Table2-4 leaves general registers and several control fields
unspecified; ResetCompletion retains that freedom instead of manufacturing
zero register values. This is not yet the global highest-priority controller. -/
structure ResetFrame where
  machine : Machine
  previousReset : Bool

def holdReset (frame : ResetFrame) : ResetFrame :=
  { machine := { frame.machine with mode := .resetHeld }, previousReset := true }

inductive ResetStep : ResetFrame → Bool → ResetFrame → Prop where
  | rise (frame : ResetFrame) (edge : frame.previousReset = false) :
      ResetStep frame true (holdReset frame)
  | held (frame : ResetFrame) (high : frame.previousReset = true) :
      ResetStep frame true (holdReset frame)
  | release (frame : ResetFrame) (after : Machine)
      (edge : frame.previousReset = true)
      (held : frame.machine.mode = .resetHeld)
      (completion : ResetCompletion frame.machine after)
      (firstFetch : after.prefetch.nextOffset = after.arch.ip) :
      ResetStep frame false ⟨after, false⟩
  | low (frame : ResetFrame) (low : frame.previousReset = false) :
      ResetStep frame false frame

def CpuMayOperate (frame : ResetFrame) : Prop :=
  frame.previousReset = false ∧ frame.machine.mode ≠ .resetHeld

/-- Intel1979 printed2-18: an inactive TEST input is retested at five-clock
intervals. Clock ticks carry no memory or I/O action. At each completed test
the interrupt controller gets a primitive boundary, independently of whether
TEST became active. Inputs.testReady already expresses the active condition,
without assuming the electrical TEST pin is active-high. -/
structure WaitFrame where
  machine : Machine
  nextIP : Word
  clocksUntilTest : Nat

def beginWait (machine : Machine) (instructionLength : Nat) : WaitFrame :=
  { machine := { machine with mode := .waiting }
    nextIP := machine.arch.ip + BitVec.ofNat 16 instructionLength
    clocksUntilTest := 5 }

def waitTick (frame : WaitFrame) : WaitFrame :=
  { frame with clocksUntilTest := frame.clocksUntilTest - 1 }

def waitAgain (frame : WaitFrame) : WaitFrame :=
  { frame with clocksUntilTest := 5 }

def waitReady (frame : WaitFrame) : WaitFrame :=
  { frame with
    machine :=
      { frame.machine with
        mode := .running
        arch := SectorLisp.X86.setIp frame.machine.arch frame.nextIP }
    clocksUntilTest := 0 }

inductive WaitEvent where
  | clock | tested (ready : Bool)
  deriving DecidableEq, Repr

inductive WaitStep : WaitFrame → WaitEvent → WaitFrame → Prop where
  | clock (frame : WaitFrame) (waiting : frame.machine.mode = .waiting)
      (notDue : 1 < frame.clocksUntilTest) :
      WaitStep frame .clock (waitTick frame)
  | inactive (frame : WaitFrame) (waiting : frame.machine.mode = .waiting)
      (due : frame.clocksUntilTest = 1) :
      WaitStep frame (.tested false) (waitAgain frame)
  | active (frame : WaitFrame) (waiting : frame.machine.mode = .waiting)
      (due : frame.clocksUntilTest = 1) :
      WaitStep frame (.tested true) (waitReady frame)

/-- The initial WAIT TEST may be active immediately. It is distinct from the
five-clock retry relation; no unconditional initial five-clock delay is added.
Actual TEST inputs and recognition at tested events must be bound by the
global controller, including STI/segment shadows, which remain open here. -/
def InitialWait (before : Machine) (instructionLength : Nat) (ready : Bool)
    (after : WaitFrame) : Prop :=
  if ready then after = waitReady (beginWait before instructionLength)
  else after = beginWait before instructionLength

def IsPrimitiveBoundary : WaitEvent → Bool
  | .tested _ => true
  | .clock => false

theorem reset_high_forbids_cpu (frame : ResetFrame) : ¬CpuMayOperate (holdReset frame) := by
  simp [CpuMayOperate, holdReset]

theorem reset_high_preserves_arch (frame : ResetFrame) :
    (holdReset frame).machine.arch = frame.machine.arch := rfl

theorem release_fixes_documented_state {frame : ResetFrame} {after : Machine}
    (completion : ResetCompletion frame.machine after) :
    after.arch.ip = 0 ∧ after.arch.flags = clearedFlags ∧
    after.mode = .running ∧ after.prefetch.bytes = [] := by
  obtain ⟨reset, mode, empty⟩ := completion
  obtain ⟨ip, cs, flags, memory⟩ := reset_postcondition reset
  exact ⟨ip, flags, mode, empty⟩

theorem inactive_test_preserves_arch (frame : WaitFrame) :
    (waitAgain frame).machine.arch = frame.machine.arch := rfl

theorem active_test_preserves_flags (frame : WaitFrame) :
    (waitReady frame).machine.arch.flags = frame.machine.arch.flags := rfl

theorem active_test_uses_decoded_next_ip (frame : WaitFrame) :
    (waitReady frame).machine.arch.ip = frame.nextIP := rfl

theorem ticks_are_not_interrupt_boundaries : IsPrimitiveBoundary .clock = false := rfl

theorem retry_period_five (frame : WaitFrame) :
    (waitAgain frame).clocksUntilTest = 5 := rfl

end ResetWait
end SectorLisp.Intel8086

#print axioms SectorLisp.Intel8086.ResetWait.reset_high_forbids_cpu
#print axioms SectorLisp.Intel8086.ResetWait.reset_high_preserves_arch
#print axioms SectorLisp.Intel8086.ResetWait.release_fixes_documented_state
#print axioms SectorLisp.Intel8086.ResetWait.inactive_test_preserves_arch
#print axioms SectorLisp.Intel8086.ResetWait.active_test_preserves_flags
#print axioms SectorLisp.Intel8086.ResetWait.active_test_uses_decoded_next_ip
#print axioms SectorLisp.Intel8086.ResetWait.ticks_are_not_interrupt_boundaries
#print axioms SectorLisp.Intel8086.ResetWait.retry_period_five
