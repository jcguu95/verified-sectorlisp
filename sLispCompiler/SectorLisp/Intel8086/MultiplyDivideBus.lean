import SectorLisp.Intel8086.OperandBus
import SectorLisp.Intel8086.MultiplyDivideAction

namespace SectorLisp.Intel8086.MultiplyDivideBus

open OperandBus MultiplyDivideAction

/-- Literal Intel1979 signed quotient minima -127 and -32767; unsigned capacity
is fixed by the typed byte/word quotient. The printed FFFFFH word-capacity
conflict remains documentary profile data, not a larger hidden destination.
This profile is not identified with later x86 or uniquely with silicon. -/
inductive SourceProfile where
  | literal1979TypedCapacity

def profile : SourceProfile := .literal1979TypedCapacity

/-- The source location/register value is read from the original snapshot.
Device effects advance World and refresh RAM before pure result/register
writes. Refresh does not replace implicit original AL/AX or word DX:AX.
Only the six affected status bits are used from undefinedFlags; control flags
remain incoming values through the existing arithmetic kernel. -/
inductive Action {World : Type} (platform : Platform World) (selected : Option Segment) :
    Instruction → ArchitecturalState → World → List BusAccess.Beat →
      DataOutcome → World → Prop where
  | execute (operation : MultiplyDivideOperation) (width : Width)
      (before : ArchitecturalState) (source : Operand width) (value : Value width)
      (undefinedFlags : Flags) (world afterRead : World) (beats : List BusAccess.Beat)
      (read : OperandBus.Read platform before (freeze before selected source)
        value world beats afterRead) :
      Action platform selected (.multiplyDivide operation width source) before world beats
        (executeManual1979 operation width (refresh platform before afterRead)
          value undefinedFlags) afterRead

/-- Byte MUL/IMUL uses original AL and writes AX; word uses AX and writes
DX:AX. DIV/IDIV uses original AX or DX:AX and writes AH:AL or DX:AX.
The typed operation/width comes from the actual decoded instruction.
Divide error yields only DataOutcome.exception, not a desired success state,
unchanged architectural failure state, or available type-0 handler. -/
def OfDecoded {World : Type} (platform : Platform World) (selected : Option Segment)
    (decoded : Decoded) (before : ArchitecturalState) (world : World)
    (beats : List BusAccess.Beat) (outcome : DataOutcome) (finalWorld : World) : Prop :=
  Action platform selected decoded.instruction before world beats outcome finalWorld

/-- The actual source read World is retained even on divide error. Root
InterruptLifecycle decides entry/saved-IP policy and handles the type-0 request;
this relation does not advance IP or assume a successful interrupt endpoint. -/
def exceptionVectorOfOutcome : DataOutcome → Option Byte
  | .completed _ => none
  | .exception request => some (exceptionVector request)

theorem refreshed_accumulator {World : Type} (platform : Platform World)
    (width : Width) (before : ArchitecturalState) (world : World) :
    accumulator width (refresh platform before world) = accumulator width before := by
  cases width <;> rfl

theorem refreshed_dividend {World : Type} (platform : Platform World)
    (width : Width) (before : ArchitecturalState) (world : World) :
    dividend width (refresh platform before world) = dividend width before := by
  cases width <;> rfl

theorem undefined_controls (old choice : Flags) :
    (MultiplyDivide.undefinedArithmeticFlags old choice).direction = old.direction ∧
    (MultiplyDivide.undefinedArithmeticFlags old choice).interrupt = old.interrupt ∧
    (MultiplyDivide.undefinedArithmeticFlags old choice).trap = old.trap :=
  MultiplyDivide.undefinedArithmeticFlags_control old choice

theorem divide_error_type0 :
    exceptionVectorOfOutcome (.exception .divideError) = some 0 := rfl

end SectorLisp.Intel8086.MultiplyDivideBus

#print axioms SectorLisp.Intel8086.MultiplyDivideBus.refreshed_accumulator
#print axioms SectorLisp.Intel8086.MultiplyDivideBus.refreshed_dividend
#print axioms SectorLisp.Intel8086.MultiplyDivideBus.undefined_controls
#print axioms SectorLisp.Intel8086.MultiplyDivideBus.divide_error_type0
