import SectorLisp.Intel8086.OperandBus
import SectorLisp.Intel8086.RegisterTransfer

namespace SectorLisp.Intel8086.TransferBus

open OperandBus BusAccess RegisterTransfer

inductive SourceRead {World : Type} (platform : Platform World)
    (before : ArchitecturalState) (selected : Option Segment) :
    {width : Width} → Source width → Value width → World → List Beat → World → Prop where
  | immediate {width : Width} (value : Value width) (world : World) :
      SourceRead platform before selected (.immediate value) value world [] world
  | operand {width : Width} (srcRef : Operand width) (value : Value width)
      (world after : World) (beats : List Beat)
      (read : Read platform before (freeze before selected srcRef) value world beats after) :
      SourceRead platform before selected (.operand srcRef) value world beats after

/-- Instruction-form guards, not heap/frame/endpoint assumptions. Actual
8086 MOV and XCHG have at least one register side; immediate MOV is permitted. -/
def LegalMov (destination : Operand width) : Source width → Prop
  | .immediate _ => True
  | .operand source => match destination, source with
    | .reg _, _ | _, .reg _ => True
    | .mem _, .mem _ => False

def LegalXchg (left right : Operand width) : Prop :=
  match left, right with
  | .reg _, _ | _, .reg _ => True
  | .mem _, .mem _ => False

def xlatTarget (before : ArchitecturalState) (selected : Option Segment) : Target :=
  .memory (SectorLisp.X86.physical (before.segments (selected.getD .ds))
    (before.regs .bx + BitVec.ofNat 16
      (SectorLisp.X86.readByteReg before .al).toNat))

/-- All operand locations and register reads use the original instruction
snapshot. Read/write device effects update World in order; architectural RAM
is refreshed from the platform. No ordinary RAM read replaces a MMIO response.
Data effects do not fetch/advance IP or impose a successful caller endpoint. -/
inductive Action {World : Type} (platform : Platform World) (selected : Option Segment) :
    Instruction → ArchitecturalState → World → List Beat → ArchitecturalState → World → Prop where
  | mov (width : Width) (before : ArchitecturalState) (destination : Operand width)
      (source : Source width) (value : Value width) (world middle after : World)
      (readBeats writeBeats : List Beat) (out : ArchitecturalState)
      (legal : LegalMov destination source)
      (read : SourceRead platform before selected source value world readBeats middle)
      (write : Write platform (refresh platform before middle)
        (freeze before selected destination) value middle writeBeats out after) :
      Action platform selected (.mov width destination source) before world
        (readBeats ++ writeBeats) out after
  | xchg (width : Width) (before : ArchitecturalState) (left right : Operand width)
      (oldLeft oldRight : Value width) (world r1 r2 w1 after : World)
      (leftRead rightRead leftWrite rightWrite : List Beat)
      (writtenLeft out : ArchitecturalState) (legal : LegalXchg left right)
      (readLeft : Read platform before (freeze before selected left)
        oldLeft world leftRead r1)
      (readRight : Read platform before (freeze before selected right)
        oldRight r1 rightRead r2)
      (writeLeft : Write platform (refresh platform before r2)
        (freeze before selected left) oldRight r2 leftWrite writtenLeft w1)
      (writeRight : Write platform writtenLeft (freeze before selected right)
        oldLeft w1 rightWrite out after) :
      Action platform selected (.xchg width left right) before world
        (leftRead ++ rightRead ++ leftWrite ++ rightWrite) out after
  | fromSegment (before : ArchitecturalState) (destination : Operand .word)
      (source : Segment) (world after : World) (beats : List Beat) (out : ArchitecturalState)
      (write : Write platform before (freeze before selected destination)
        (before.segments source) world beats out after) :
      Action platform selected (.movFromSegment destination source) before world beats out after
  | toSegment (before : ArchitecturalState) (destination : Segment)
      (source : Operand .word) (value : Word) (world after : World) (beats : List Beat)
      (read : Read platform before (freeze before selected source) value world beats after) :
      Action platform selected (.movToSegment destination source) before world beats
        (movToSegmentData (refresh platform before after) destination value) after
  | lea (before : ArchitecturalState) (destination : Reg) (address : EA16) (world : World) :
      Action platform selected (.lea destination address) before world []
        (SectorLisp.X86.setReg before destination (effectiveOffset before address)) world
  | lds (before : ArchitecturalState) (destination : Reg) (address : EA16)
      (offset segment : Word) (world middle after : World) (first second : List Beat)
      (readOffset : ReadWord platform.bus world
        (.memory (operandAddress before selected address)) offset first middle)
      (readSegment : ReadWord platform.bus middle
        (.memory (operandAddress before selected address + 2)) segment second after) :
      Action platform selected (.lds destination address) before world (first ++ second)
        (movToSegmentData (SectorLisp.X86.setReg (refresh platform before after)
          destination offset) .ds segment) after
  | les (before : ArchitecturalState) (destination : Reg) (address : EA16)
      (offset segment : Word) (world middle after : World) (first second : List Beat)
      (readOffset : ReadWord platform.bus world
        (.memory (operandAddress before selected address)) offset first middle)
      (readSegment : ReadWord platform.bus middle
        (.memory (operandAddress before selected address + 2)) segment second after) :
      Action platform selected (.les destination address) before world (first ++ second)
        (movToSegmentData (SectorLisp.X86.setReg (refresh platform before after)
          destination offset) .es segment) after
  | xlat (before : ArchitecturalState) (value : Byte) (world after : World)
      (read : platform.bus.step world (.readByte (xlatTarget before selected) value) after) :
      Action platform selected .xlat before world [.readByte (xlatTarget before selected) value]
        (writeAccumulator .byte (refresh platform before after) value) after

/-- Segment-load shadow rules are root-controller work. The MOV-to-segment
constructor above does not silently apply that rule to LDS/LES, and changing
CS does not silently flush/replace captured prefetch bytes in this data layer. -/
theorem xlat_target (before : ArchitecturalState) (selected : Option Segment) :
    xlatTarget before selected = .memory
      (SectorLisp.X86.physical (before.segments (selected.getD .ds))
        (before.regs .bx + BitVec.ofNat 16
          (SectorLisp.X86.readByteReg before .al).toNat)) := rfl

end SectorLisp.Intel8086.TransferBus

#print axioms SectorLisp.Intel8086.TransferBus.xlat_target
