import SectorLisp.Intel8086.ShiftRotate
import SectorLisp.Intel8086.ArithmeticBus

namespace SectorLisp.Intel8086
namespace ShiftRotateBus

/-- The core manual gives CL0..255 and fixed table transfer counts, but does
not explicitly isolate every zero-count operand/flag bus effect. Preserve
that audit gap as finite named profiles; no profile guesses a CPU endpoint.
These choices are not yet certificates of particular silicon behavior. -/
inductive ZeroCountAccess where
  | noOperandAccess | readOnly | readAndRewrite
  deriving DecidableEq, Repr

inductive ZeroCountFlags where
  | preserve | applyFamilyRules
  deriving DecidableEq, Repr

structure ZeroCountProfile where
  access : ZeroCountAccess
  flags : ZeroCountFlags

def chosenCount (before : ArchitecturalState) : ShiftCount → Byte
  | .one => 1
  | .cl => SectorLisp.X86.readByteReg before .cl

/-- Undefined choices affect only the operation family's status flags.
Rotates retain PF/AF/ZF/SF; every case retains DF/IF/TF. No count mask is used. -/
def zeroFlags (policy : ZeroCountFlags) (width : Width) (operation : ShiftRotateOperation)
    (value : Value width) (old choice : Flags) : Flags :=
  match policy with
  | .preserve => old
  | .applyFamilyRules =>
      if ShiftRotate.isRotate operation then
        { old with carry := choice.carry, overflow := choice.overflow }
      else
        { old with
          carry := choice.carry
          overflow := choice.overflow
          auxiliary := choice.auxiliary
          parity := Arithmetic.lowByteParity value.toNat
          zero := value == 0
          sign := ShiftRotate.signBit width value }

def positiveFlags (width : Width) (operation : ShiftRotateOperation)
    (value : Value width) (old choice : Flags) (count : Byte) : Flags :=
  ShiftRotate.resultFlags width operation value old count choice.auxiliary choice.overflow

/-- Intel1979 printed2-39/40. Positive counts use actual operand reads and
the full OLD CL, then write the iterated value. Register values and operand
addresses remain from the original instruction state. Undefined AF/OF are
separate bounded inputs; other result flags come from the kernel.
Zero profiles retain the operand value and explicitly expose possible bus
effects, rather than hiding a same-value memory rewrite under MMIO. -/
inductive Action {World : Type} (platform : OperandBus.Platform World)
    (selected : Option Segment) (profile : ZeroCountProfile) :
    Instruction → ArchitecturalState → World → List BusAccess.Beat →
      ArchitecturalState → World → Prop where
  | positive (width : Width) (operation : ShiftRotateOperation) (operand : Operand width)
      (count : ShiftCount) (before after : ArchitecturalState) (choice : Flags)
      (world readWorld finalWorld : World) (value : Value width)
      (readBeats writeBeats : List BusAccess.Beat)
      (nonzero : (chosenCount before count).toNat ≠ 0)
      (read : OperandBus.Read platform before (OperandBus.freeze before selected operand)
        value world readBeats readWorld)
      (write : OperandBus.Write platform
        (ArithmeticBus.flagged platform before readWorld
          (positiveFlags width operation value before.flags choice (chosenCount before count)))
        (OperandBus.freeze before selected operand)
        (ShiftRotate.result width operation value before.flags (chosenCount before count)).value
        readWorld writeBeats after finalWorld) :
      Action platform selected profile (.shiftRotate operation width operand count)
        before world (readBeats ++ writeBeats) after finalWorld
  | zeroNoAccess (width : Width) (operation : ShiftRotateOperation) (operand : Operand width)
      (count : ShiftCount) (before : ArchitecturalState) (world : World)
      (zero : (chosenCount before count).toNat = 0)
      (access : profile.access = .noOperandAccess)
      (noFlagEvaluation : profile.flags = .preserve) :
      Action platform selected profile (.shiftRotate operation width operand count)
        before world []
        (ArithmeticBus.flagged platform before world before.flags)
        world
  | zeroReadOnly (width : Width) (operation : ShiftRotateOperation) (operand : Operand width)
      (count : ShiftCount) (before : ArchitecturalState) (choice : Flags)
      (world finalWorld : World) (value : Value width) (beats : List BusAccess.Beat)
      (zero : (chosenCount before count).toNat = 0) (access : profile.access = .readOnly)
      (read : OperandBus.Read platform before (OperandBus.freeze before selected operand)
        value world beats finalWorld) :
      Action platform selected profile (.shiftRotate operation width operand count)
        before world beats
        (ArithmeticBus.flagged platform before finalWorld
          (zeroFlags profile.flags width operation value before.flags choice))
        finalWorld
  | zeroRewrite (width : Width) (operation : ShiftRotateOperation) (operand : Operand width)
      (count : ShiftCount) (before after : ArchitecturalState) (choice : Flags)
      (world readWorld finalWorld : World) (value : Value width)
      (readBeats writeBeats : List BusAccess.Beat)
      (zero : (chosenCount before count).toNat = 0) (access : profile.access = .readAndRewrite)
      (read : OperandBus.Read platform before (OperandBus.freeze before selected operand)
        value world readBeats readWorld)
      (write : OperandBus.Write platform
        (ArithmeticBus.flagged platform before readWorld
          (zeroFlags profile.flags width operation value before.flags choice))
        (OperandBus.freeze before selected operand) value readWorld writeBeats after finalWorld) :
      Action platform selected profile (.shiftRotate operation width operand count)
        before world (readBeats ++ writeBeats) after finalWorld

theorem one_is_one (before : ArchitecturalState) : chosenCount before .one = 1 := rfl

theorem cl_is_full_old_byte (before : ArchitecturalState) :
    chosenCount before .cl = SectorLisp.X86.readByteReg before .cl := rfl

theorem zero_flags_preserve_control (policy : ZeroCountFlags) (width : Width)
    (operation : ShiftRotateOperation) (value : Value width) (old choice : Flags) :
    (zeroFlags policy width operation value old choice).direction = old.direction ∧
    (zeroFlags policy width operation value old choice).interrupt = old.interrupt ∧
    (zeroFlags policy width operation value old choice).trap = old.trap := by
  cases policy <;> cases operation <;> exact ⟨rfl, rfl, rfl⟩

end ShiftRotateBus
end SectorLisp.Intel8086

#print axioms SectorLisp.Intel8086.ShiftRotateBus.one_is_one
#print axioms SectorLisp.Intel8086.ShiftRotateBus.cl_is_full_old_byte
#print axioms SectorLisp.Intel8086.ShiftRotateBus.zero_flags_preserve_control
