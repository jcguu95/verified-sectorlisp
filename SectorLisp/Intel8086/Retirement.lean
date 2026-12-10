import SectorLisp.Intel8086.Instruction
import SectorLisp.Intel8086.InterruptControl
import SectorLisp.Intel8086.PrefetchQueue
import SectorLisp.Intel8086.ControlFlow

namespace SectorLisp.Intel8086
namespace Retirement

/-- This source-only data layer takes the actual machine after an instruction
family has completed. It does not assert that an arbitrary supplied machine
was produced by executing that instruction: the full Execute/Retire bridge
must establish that separately. Queues already consumed by decoding are kept.
Intel1979 printed2-24,2-28,2-44..48. -/
inductive Outcome where
  | completed | divideError
  deriving DecidableEq, Repr

/-- The core pages specify IRET's first following-instruction trap, but do not
by themselves settle every POPF/TF sampling case. Both candidate sampling
rules are named, with no default or silicon-equivalence claim. -/
inductive TrapSampling where
  | instructionStart | instructionEnd
  deriving DecidableEq, Repr

def windowFor : Instruction → InterruptWindow
  | .movToSegment _ _ | .popSegment _ => ⟨true, true, true⟩
  | .flags .sti => ⟨false, true, false⟩
  | .iret => ⟨false, true, true⟩
  | _ => ⟨false, false, false⟩

/-- A fresh window replaces the previous instruction's window. Prefix bytes
never call this operation on their own. WAIT/REP primitive boundaries are
distinct from a completed instruction and must not consume a window here. -/
def trapAt (sampling : TrapSampling) (began completed : ArchitecturalState) : Bool :=
  match sampling with
  | .instructionStart => began.flags.trap
  | .instructionEnd => completed.flags.trap

def internalFor (instruction : Instruction) (began : ArchitecturalState)
    (outcome : Outcome) : Option Byte :=
  match instruction with
  | .interrupt vector => some vector
  | .into => if began.flags.overflow then some (BitVec.ofNat 8 4) else none
  | .multiplyDivide .div _ _ | .multiplyDivide .idiv _ _ =>
      match outcome with
      | .divideError => some 0
      | .completed => none
  | _ => none

/-- Taken control transfers flush even if their target equals the sequential
IP. A non-taken conditional jump keeps the already-prefetched queue. MOV to
CS is represented by the documented broad instruction IR; legality and the
precise CS-load queue rule remain explicit correspondence obligations. -/
def needsQueueReset (instruction : Instruction) (began : ArchitecturalState) : Bool :=
  match instruction with
  | .callNear _ | .callFar _ | .jumpNear _ | .jumpFar _
  | .returnNear _ | .returnFar _ | .iret => true
  | .conditionalJump condition _ => ControlFlow.conditionHolds began.flags condition
  | .loop condition _ => ControlFlow.loopTaken began condition
  | .movToSegment .cs _ => true
  | _ => false

def completedMode : Instruction → ExecutionMode
  | .halt => .halted
  | _ => .running

def finishData (instruction : Instruction) (began completed : Machine)
    (outcome : Outcome) (sampling : TrapSampling) : Machine :=
  let retired : Machine :=
    { completed with
      mode := completedMode instruction
      recognition := windowFor instruction
      pending :=
        { completed.pending with
          internal := internalFor instruction began.arch outcome
          singleStep := trapAt sampling began.arch completed.arch }
      locked := false
      queueOperation := .none }
  if needsQueueReset instruction began.arch then Prefetch.reinitialize retired else retired

theorem sti_defers_only_maskable :
    (windowFor (.flags .sti)).maskableDeferred = true ∧
    (windowFor (.flags .sti)).externalDeferred = false := ⟨rfl, rfl⟩

theorem iret_defers_maskable_and_trap :
    (windowFor .iret).maskableDeferred = true ∧
    (windowFor .iret).singleStepDeferred = true := ⟨rfl, rfl⟩

theorem segment_move_defers (segment : Segment) (source : Operand .word) :
    (windowFor (.movToSegment segment source)).externalDeferred = true ∧
    (windowFor (.movToSegment segment source)).singleStepDeferred = true := ⟨rfl, rfl⟩

theorem next_plain_instruction_consumes_window (width : Width)
    (destination : Operand width) (source : Source width) :
    windowFor (.mov width destination source) = ⟨false, false, false⟩ := rfl

theorem finish_keeps_actual_arch (instruction : Instruction) (began completed : Machine)
    (outcome : Outcome) (sampling : TrapSampling) :
    (finishData instruction began completed outcome sampling).arch = completed.arch := by
  cases choice : needsQueueReset instruction began.arch <;>
    simp [finishData, choice, Prefetch.reinitialize]

theorem finish_preserves_nmi_latch (instruction : Instruction) (began completed : Machine)
    (outcome : Outcome) (sampling : TrapSampling) :
    (finishData instruction began completed outcome sampling).pending.nmi =
      completed.pending.nmi := by
  cases choice : needsQueueReset instruction began.arch <;>
    simp [finishData, choice, Prefetch.reinitialize]

theorem finish_releases_instruction_lock (instruction : Instruction) (began completed : Machine)
    (outcome : Outcome) (sampling : TrapSampling) :
    (finishData instruction began completed outcome sampling).locked = false := by
  cases choice : needsQueueReset instruction began.arch <;>
    simp [finishData, choice, Prefetch.reinitialize]

theorem iret_clears_queue (began completed : Machine) (outcome : Outcome)
    (sampling : TrapSampling) :
    (finishData .iret began completed outcome sampling).prefetch.bytes = [] := rfl

theorem untaken_jump_keeps_queue (began completed : Machine) (condition : Condition)
    (displacement : Byte) (outcome : Outcome) (sampling : TrapSampling)
    (untaken : ControlFlow.conditionHolds began.arch.flags condition = false) :
    (finishData (.conditionalJump condition displacement) began completed outcome sampling).prefetch =
      completed.prefetch := by
  simp [finishData, needsQueueReset, untaken]

theorem software_type_from_instruction (began : ArchitecturalState) (vector : Byte)
    (outcome : Outcome) : internalFor (.interrupt vector) began outcome = some vector := rfl

end Retirement
end SectorLisp.Intel8086

#print axioms SectorLisp.Intel8086.Retirement.sti_defers_only_maskable
#print axioms SectorLisp.Intel8086.Retirement.iret_defers_maskable_and_trap
#print axioms SectorLisp.Intel8086.Retirement.segment_move_defers
#print axioms SectorLisp.Intel8086.Retirement.next_plain_instruction_consumes_window
#print axioms SectorLisp.Intel8086.Retirement.finish_keeps_actual_arch
#print axioms SectorLisp.Intel8086.Retirement.finish_preserves_nmi_latch
#print axioms SectorLisp.Intel8086.Retirement.finish_releases_instruction_lock
#print axioms SectorLisp.Intel8086.Retirement.iret_clears_queue
#print axioms SectorLisp.Intel8086.Retirement.untaken_jump_keeps_queue
#print axioms SectorLisp.Intel8086.Retirement.software_type_from_instruction
