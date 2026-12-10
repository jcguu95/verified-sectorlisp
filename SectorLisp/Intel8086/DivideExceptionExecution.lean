import SectorLisp.Intel8086.ExecutionData
import SectorLisp.Intel8086.InterruptLifecycle

namespace SectorLisp.Intel8086
namespace DivideExceptionExecution

inductive Kind where
  | unsigned | signed

def operation : Kind → MultiplyDivideOperation
  | .unsigned => .div
  | .signed => .idiv

/-- Printed2-37/PDF60 explicitly leaves quotient/remainder and six status
flags undefined on divide error. The arbitrary typed choices below express
that documented nondeterminism; controls DF/IF/TF, other registers, segments
and the actual device-read World are not supplied as arbitrary answers. -/
def exceptionImage {World : Type} (platform : OperandBus.Platform World)
    (width : Width) (before : ArchitecturalState) (world : World)
    (quotient remainder : Value width) (statusChoice : Flags) : ArchitecturalState :=
  MultiplyDivideAction.writeQuotient width (OperandBus.refresh platform before world)
    quotient remainder (MultiplyDivide.undefinedArithmeticFlags before.flags statusChoice)

/-- No actual bus exception means no constructor. Source overlaps with AX/DX
are already frozen/read in MultiplyDivideBus.Action before any undefined
quotient/remainder image is chosen. Its final World includes actual device
read effects, never a rollback to the initial World. -/
inductive DataExceptionOutcome {World : Type} (platform : OperandBus.Platform World)
    (selected : Option Segment) : Instruction → ArchitecturalState → World →
    List BusAccess.Beat → ArchitecturalState → World → Prop where
  | actual (kind : Kind) (width : Width) (source : Operand width)
      (before : ArchitecturalState) (world finalWorld : World) (beats : List BusAccess.Beat)
      (quotient remainder : Value width) (statusChoice : Flags)
      (exception : MultiplyDivideBus.Action platform selected
        (.multiplyDivide (operation kind) width source) before world beats
        (.exception .divideError) finalWorld) :
      DataExceptionOutcome platform selected (.multiplyDivide (operation kind) width source)
        before world beats (exceptionImage platform width before finalWorld quotient remainder statusChoice)
        finalWorld

/-- Named literal1979 following-instruction IP policy: printed2-25 describes
an internal type0 immediately following execution; printed2-26 describes the
saved address of the next instruction. This is not a modern restart-fault IP
profile and does not claim an independently established silicon equivalence. -/
def retireException (sampling : Retirement.TrapSampling) (kind : Kind) (width : Width)
    (source : Operand width) (original consumed : Machine) (raw : RawPrefixes)
    (length : Nat) (image : ArchitecturalState) : Machine :=
  Retirement.finishData (.multiplyDivide (operation kind) width source) original
    { ExecutionData.beginInstruction consumed raw with
      arch := { image with ip := original.arch.ip + BitVec.ofNat 16 length } }
    .divideError sampling

/-- Additive exception endpoint, separate from ExecutionData.Action's
completed outcomes. Exact parsed instruction, prefix context, actual source
read and exceptional result are mandatory; the endpoint is computed.
Per-beat cycle/input coherence must be composed with RequestEpochInput, not
inferred solely from this abstract typed OperandBus read relation. -/
inductive RetiredException {World : Type} (platform : OperandBus.Platform World)
    (sampling : Retirement.TrapSampling) : Machine → World → List PrefetchBus.Event →
    List BusAccess.Beat → Machine → World → Prop where
  | actual (original consumed : Machine) (world readWorld finalWorld : World)
      (parsed : ExecutionData.Parsed platform original consumed world readWorld)
      (kind : Kind) (width : Width) (source : Operand width) (selected : Option Segment)
      (image : ArchitecturalState) (beats : List BusAccess.Beat)
      (decoded : parsed.decoded.instruction = .multiplyDivide (operation kind) width source)
      (context : ExecutionData.completedContext parsed.decoded.rawPrefixes = .ok selected)
      (exception : DataExceptionOutcome platform selected
        (.multiplyDivide (operation kind) width source) consumed.arch readWorld beats image finalWorld) :
      RetiredException platform sampling original world parsed.events beats
        (retireException sampling kind width source original consumed parsed.decoded.rawPrefixes
          parsed.decoded.length image) finalWorld

theorem exception_image_retains_actual_ram {World : Type} (platform : OperandBus.Platform World)
    (width : Width) (before : ArchitecturalState) (world : World)
    (quotient remainder : Value width) (statusChoice : Flags) :
    (exceptionImage platform width before world quotient remainder statusChoice).memory = platform.ram world := by
  cases width <;> rfl

theorem exception_image_preserves_controls {World : Type} (platform : OperandBus.Platform World)
    (width : Width) (before : ArchitecturalState) (world : World)
    (quotient remainder : Value width) (statusChoice : Flags) :
    (exceptionImage platform width before world quotient remainder statusChoice).flags.direction = before.flags.direction ∧
    (exceptionImage platform width before world quotient remainder statusChoice).flags.interrupt = before.flags.interrupt ∧
    (exceptionImage platform width before world quotient remainder statusChoice).flags.trap = before.flags.trap := by
  cases width <;> exact ⟨rfl, rfl, rfl⟩

theorem exception_image_preserves_segments_and_ip {World : Type}
    (platform : OperandBus.Platform World) (width : Width) (before : ArchitecturalState)
    (world : World) (quotient remainder : Value width) (statusChoice : Flags) :
    (exceptionImage platform width before world quotient remainder statusChoice).segments = before.segments ∧
    (exceptionImage platform width before world quotient remainder statusChoice).ip = before.ip := by
  cases width <;> exact ⟨rfl, rfl⟩

theorem byte_exception_only_replaces_ax {World : Type} (platform : OperandBus.Platform World)
    (before : ArchitecturalState) (world : World) (quotient remainder : Value .byte)
    (statusChoice : Flags) (register : Reg) (other : register ≠ .ax) :
    (exceptionImage platform .byte before world quotient remainder statusChoice).regs register = before.regs register := by
  cases register <;> simp_all [exceptionImage, MultiplyDivideAction.writeQuotient, OperandBus.refresh, SectorLisp.X86.setReg]

theorem word_exception_only_replaces_ax_dx {World : Type} (platform : OperandBus.Platform World)
    (before : ArchitecturalState) (world : World) (quotient remainder : Value .word)
    (statusChoice : Flags) (register : Reg) (notAx : register ≠ .ax) (notDx : register ≠ .dx) :
    (exceptionImage platform .word before world quotient remainder statusChoice).regs register = before.regs register := by
  cases register <;> simp_all [exceptionImage, MultiplyDivideAction.writeQuotient, OperandBus.refresh, SectorLisp.X86.setReg]

theorem retire_has_internal_type0 (sampling : Retirement.TrapSampling) (kind : Kind) (width : Width)
    (source : Operand width) (original consumed : Machine) (raw : RawPrefixes)
    (length : Nat) (image : ArchitecturalState) :
    (retireException sampling kind width source original consumed raw length image).pending.internal = some 0 := by
  cases kind <;> rfl

theorem retire_uses_original_next_ip (sampling : Retirement.TrapSampling) (kind : Kind) (width : Width)
    (source : Operand width) (original consumed : Machine) (raw : RawPrefixes)
    (length : Nat) (image : ArchitecturalState) :
    (retireException sampling kind width source original consumed raw length image).arch.ip =
      original.arch.ip + BitVec.ofNat 16 length := by
  cases kind <;> rfl

theorem retire_releases_lock (sampling : Retirement.TrapSampling) (kind : Kind) (width : Width)
    (source : Operand width) (original consumed : Machine) (raw : RawPrefixes)
    (length : Nat) (image : ArchitecturalState) :
    (retireException sampling kind width source original consumed raw length image).locked = false := by
  cases kind <;> rfl

theorem retired_has_internal_type0 {World : Type} {platform : OperandBus.Platform World}
    {sampling : Retirement.TrapSampling} {original final : Machine} {world finalWorld : World}
    {fetch : List PrefetchBus.Event} {beats : List BusAccess.Beat}
    (retired : RetiredException platform sampling original world fetch beats final finalWorld) :
    final.pending.internal = some 0 := by
  cases retired
  exact retire_has_internal_type0 _ _ _ _ _ _ _ _ _

/-- Internal type0 wins over NMI/INTR even if IF is clear. This proves an
internal-entry decision, not INTA, stack completion or handler success. -/
theorem retired_type0_has_priority {World : Type} {platform : OperandBus.Platform World}
    {sampling : Retirement.TrapSampling} {original final : Machine} {world finalWorld : World}
    {fetch : List PrefetchBus.Event} {beats : List BusAccess.Beat}
    (retired : RetiredException platform sampling original world fetch beats final finalWorld)
    (inputs : Inputs) :
    InterruptControl.chooseBoundary final.arch.flags final.pending final.recognition inputs.intr =
      .enter (.internal 0) :=
  InterruptControl.internal_priority _ _ _ _ 0 (retired_has_internal_type0 retired)

theorem retired_type0_does_not_acknowledge {World : Type} {platform : OperandBus.Platform World}
    {sampling : Retirement.TrapSampling} {original final : Machine} {world finalWorld : World}
    {fetch : List PrefetchBus.Event} {beats : List BusAccess.Beat}
    (retired : RetiredException platform sampling original world fetch beats final finalWorld)
    (inputs : Inputs) :
    InterruptControl.chooseBoundary final.arch.flags final.pending final.recognition inputs.intr ≠ .acknowledge := by
  rw [retired_type0_has_priority retired inputs]
  intro impossible
  cases impossible

/-- Actual next lifecycle event enters only the prefix. Any subsequent stack
writes and vector reads must be actual InterruptBus/Lifecycle steps. There
is no complete handler or acknowledge response among these premises. -/
theorem retired_enters_actual_internal_prefix {World : Type}
    (environment : InterruptLifecycle.Environment World)
    {sampling : Retirement.TrapSampling} {original final : Machine} {world finalWorld : World}
    {fetch : List PrefetchBus.Event} {beats : List BusAccess.Beat}
    (retired : RetiredException environment.platform sampling original world fetch beats final finalWorld)
    (inputs : Inputs) (low : inputs.reset = false) :
    InterruptLifecycle.Step environment (InterruptLifecycle.atBoundary final finalWorld inputs)
      (.recognized (.internal 0))
      (InterruptLifecycle.beginCause (InterruptLifecycle.atBoundary final finalWorld inputs)
        (.internal 0) final.arch.ip) := by
  have running : final.mode = .running := by
    cases retired
    rfl
  exact InterruptLifecycle.Step.recognized (InterruptLifecycle.atBoundary final finalWorld inputs)
    (.internal 0) rfl running low (retired_type0_has_priority retired inputs)

/- OPEN: actual RequestEpochInput source-read/cycle trace correspondence,
RESET in incomplete divisor-read/entry primitives; global InputControl
exception dispatch; status/quotient nondeterminism coverage proofs; literal
saved-IP policy correspondence; physical clock/pulse semantics. No failed
DIV is an ExecutionData.Action.completed identity. -/

end DivideExceptionExecution
end SectorLisp.Intel8086

#print axioms SectorLisp.Intel8086.DivideExceptionExecution.exception_image_retains_actual_ram
#print axioms SectorLisp.Intel8086.DivideExceptionExecution.exception_image_preserves_controls
#print axioms SectorLisp.Intel8086.DivideExceptionExecution.exception_image_preserves_segments_and_ip
#print axioms SectorLisp.Intel8086.DivideExceptionExecution.byte_exception_only_replaces_ax
#print axioms SectorLisp.Intel8086.DivideExceptionExecution.word_exception_only_replaces_ax_dx
#print axioms SectorLisp.Intel8086.DivideExceptionExecution.retire_has_internal_type0
#print axioms SectorLisp.Intel8086.DivideExceptionExecution.retire_uses_original_next_ip
#print axioms SectorLisp.Intel8086.DivideExceptionExecution.retire_releases_lock
#print axioms SectorLisp.Intel8086.DivideExceptionExecution.retired_has_internal_type0
#print axioms SectorLisp.Intel8086.DivideExceptionExecution.retired_type0_has_priority
#print axioms SectorLisp.Intel8086.DivideExceptionExecution.retired_type0_does_not_acknowledge
#print axioms SectorLisp.Intel8086.DivideExceptionExecution.retired_enters_actual_internal_prefix
