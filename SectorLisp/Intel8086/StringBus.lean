import SectorLisp.Intel8086.OperandBus
import SectorLisp.Intel8086.StringData

namespace SectorLisp.Intel8086.StringBus

open OperandBus BusAccess StringData

/-- One string iteration contains the actual platform read/write responses.
Addresses and accumulator values are captured from the same original state;
only the RAM projection is refreshed after device effects. The root controller
handles interrupts/prefetch between REP iterations, not an atomic whole loop. -/
inductive Iteration {World : Type} (platform : Platform World) (selected : Option Segment) :
    StringOperation → Width → ArchitecturalState → World → List Beat →
      ArchitecturalState → World → Prop where
  | movs (width : Width) (before stored : ArchitecturalState) (value : Value width)
      (world middle after : World) (readBeats writeBeats : List Beat)
      (read : Read platform before (.memory (sourceTarget before selected))
        value world readBeats middle)
      (write : Write platform (refresh platform before middle)
        (.memory (destinationTarget before)) value middle writeBeats stored after) :
      Iteration platform selected .movs width before world (readBeats ++ writeBeats)
        (finishIteration .movs width stored value 0) after
  | cmps (width : Width) (before : ArchitecturalState) (source destination : Value width)
      (world middle after : World) (sourceBeats destinationBeats : List Beat)
      (readSource : Read platform before (.memory (sourceTarget before selected))
        source world sourceBeats middle)
      (readDestination : Read platform before (.memory (destinationTarget before))
        destination middle destinationBeats after) :
      Iteration platform selected .cmps width before world (sourceBeats ++ destinationBeats)
        (finishIteration .cmps width (refresh platform before after) source destination) after
  | stos (width : Width) (before stored : ArchitecturalState)
      (world after : World) (beats : List Beat)
      (write : Write platform before (.memory (destinationTarget before))
        (readAccumulator width before) world beats stored after) :
      Iteration platform selected .stos width before world beats
        (finishIteration .stos width stored (readAccumulator width before) 0) after
  | lods (width : Width) (before : ArchitecturalState) (source : Value width)
      (world after : World) (beats : List Beat)
      (read : Read platform before (.memory (sourceTarget before selected))
        source world beats after) :
      Iteration platform selected .lods width before world beats
        (finishIteration .lods width (refresh platform before after) source 0) after
  | scas (width : Width) (before : ArchitecturalState) (destination : Value width)
      (world after : World) (beats : List Beat)
      (read : Read platform before (.memory (destinationTarget before))
        destination world beats after) :
      Iteration platform selected .scas width before world beats
        (finishIteration .scas width (refresh platform before after) 0 destination) after

/-- A REP unit either skips all bus work at CX=0, or performs exactly one
iteration and decrements the original count. Continuation uses the newly
posted comparison ZF. This exposes a genuine interruptible boundary; it does
not assume a complete successful string run or an available I/O environment.
Unsupported prefix/form pairs have no invented identity/data interpretation. -/
inductive RepeatStep {World : Type} (platform : Platform World) (selected : Option Segment)
    (repeatKind : RepeatKind) (operation : StringOperation) (width : Width) :
    ArchitecturalState → World → List Beat → ArchitecturalState → World → Bool → Prop where
  | zero (before : ArchitecturalState) (world : World)
      (empty : before.regs .cx = 0)
      (supported : repeatContinues repeatKind operation before = some false) :
      RepeatStep platform selected repeatKind operation width before world [] before world false
  | iteration (before iterated : ArchitecturalState) (world after : World)
      (beats : List Beat) (continues : Bool) (nonempty : before.regs .cx ≠ 0)
      (body : Iteration platform selected operation width before world beats iterated after)
      (decision : repeatContinues repeatKind operation (decrementRepeatCount iterated) = some continues) :
      RepeatStep platform selected repeatKind operation width before world beats
        (decrementRepeatCount iterated) after continues

/-- No MMIO read is replaced by a pure memory snapshot, and no string source
segment override changes the fixed destination ES segment. Prefix selection,
interrupt restart and code-queue retention remain explicit root policy. -/
theorem source_target_override (before : ArchitecturalState) (segment : Segment) :
    sourceTarget before (some segment) =
      SectorLisp.X86.physical (before.segments segment) (before.regs .si) := rfl

theorem destination_fixed_es (before : ArchitecturalState) :
    destinationTarget before = SectorLisp.X86.physical (before.segments .es) (before.regs .di) := rfl

end SectorLisp.Intel8086.StringBus

#print axioms SectorLisp.Intel8086.StringBus.source_target_override
#print axioms SectorLisp.Intel8086.StringBus.destination_fixed_es
