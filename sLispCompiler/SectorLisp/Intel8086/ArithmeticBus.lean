import SectorLisp.Intel8086.Arithmetic
import SectorLisp.Intel8086.OperandBus

namespace SectorLisp.Intel8086
namespace ArithmeticBus

/-- Register reads and memory locations come from the original instruction
state. Device reads chain the actual world. Valid8086 forms have at most one
memory operand; the decoder/form proof must establish that restriction, not
the broad typed IR alone. Intel1979 printed2-35..38 and4-18..21. -/
inductive ReadSource {World : Type} (platform : OperandBus.Platform World)
    (before : ArchitecturalState) (selected : Option Segment) :
    {width : Width} → Source width → Value width → World → List BusAccess.Beat → World → Prop where
  | immediate (value : Value width) (world : World) :
      ReadSource platform before selected (.immediate value) value world [] world
  | operand (operand : Operand width) (value : Value width) (world after : World)
      (beats : List BusAccess.Beat)
      (read : OperandBus.Read platform before (OperandBus.freeze before selected operand)
        value world beats after) :
      ReadSource platform before selected (.operand operand) value world beats after

def flagged {World : Type} (platform : OperandBus.Platform World)
    (before : ArchitecturalState) (world : World) (flags : Flags) : ArchitecturalState :=
  { OperandBus.refresh platform before world with flags := flags }

/-- Result values and defined flags are computed by the arithmetic kernel
from actual operand reads and the OLD carry. Only logical AF is a separate
undefined choice. CMP and TEST expose read effects and have no write action:
under MMIO this does not imply that the device world or RAM stayed unchanged.
IP advance, queue handling, LOCK and interrupt recognition are retirement. -/
inductive Action {World : Type} (platform : OperandBus.Platform World)
    (selected : Option Segment) : Instruction → ArchitecturalState → World →
      List BusAccess.Beat → ArchitecturalState → World → Prop where
  | aluWrite (operation : AluOperation) (width : Width)
      (destination : Operand width) (source : Source width) (before after : ArchitecturalState)
      (world leftWorld readWorld finalWorld : World) (left right : Value width)
      (leftBeats rightBeats writeBeats : List BusAccess.Beat) (undefinedAF : Bool)
      (writes : Arithmetic.aluWrites operation = true)
      (leftRead : OperandBus.Read platform before (OperandBus.freeze before selected destination)
        left world leftBeats leftWorld)
      (rightRead : ReadSource platform before selected source right leftWorld rightBeats readWorld)
      (write : OperandBus.Write platform
        (flagged platform before readWorld
          (Arithmetic.aluFlags width operation left right before.flags undefinedAF))
        (OperandBus.freeze before selected destination)
        (Arithmetic.aluResult width operation left right before.flags.carry)
        readWorld writeBeats after finalWorld) :
      Action platform selected (.alu operation width destination source) before world
        (leftBeats ++ rightBeats ++ writeBeats) after finalWorld
  | compare (width : Width) (destination : Operand width) (source : Source width)
      (before : ArchitecturalState) (world leftWorld finalWorld : World)
      (left right : Value width) (leftBeats rightBeats : List BusAccess.Beat)
      (leftRead : OperandBus.Read platform before (OperandBus.freeze before selected destination)
        left world leftBeats leftWorld)
      (rightRead : ReadSource platform before selected source right leftWorld rightBeats finalWorld) :
      Action platform selected (.alu .cmp width destination source) before world
        (leftBeats ++ rightBeats)
        (flagged platform before finalWorld (Arithmetic.aluFlags width .cmp left right before.flags false))
        finalWorld
  | test (width : Width) (destination : Operand width) (source : Source width)
      (before : ArchitecturalState) (world leftWorld finalWorld : World)
      (left right : Value width) (leftBeats rightBeats : List BusAccess.Beat) (undefinedAF : Bool)
      (leftRead : OperandBus.Read platform before (OperandBus.freeze before selected destination)
        left world leftBeats leftWorld)
      (rightRead : ReadSource platform before selected source right leftWorld rightBeats finalWorld) :
      Action platform selected (.test width destination source) before world
        (leftBeats ++ rightBeats)
        (flagged platform before finalWorld (Arithmetic.testFlags width left right before.flags undefinedAF))
        finalWorld
  | unary (operation : UnaryOperation) (width : Width) (operand : Operand width)
      (before after : ArchitecturalState) (world readWorld finalWorld : World)
      (value : Value width) (readBeats writeBeats : List BusAccess.Beat)
      (read : OperandBus.Read platform before (OperandBus.freeze before selected operand)
        value world readBeats readWorld)
      (write : OperandBus.Write platform
        (flagged platform before readWorld (Arithmetic.unaryFlags width operation value before.flags))
        (OperandBus.freeze before selected operand) (Arithmetic.unaryResult width operation value)
        readWorld writeBeats after finalWorld) :
      Action platform selected (.unary operation width operand) before world
        (readBeats ++ writeBeats) after finalWorld

theorem operand_write_preserves_flags {World : Type} {platform : OperandBus.Platform World}
    {before after : ArchitecturalState} {width : Width} {location : OperandBus.Location width}
    {value : Value width} {world finalWorld : World} {beats : List BusAccess.Beat}
    (write : OperandBus.Write platform before location value world beats after finalWorld) :
    after.flags = before.flags := by
  cases write <;> rfl

theorem flagged_preserves_registers {World : Type} (platform : OperandBus.Platform World)
    (before : ArchitecturalState) (world : World) (flags : Flags) :
    (flagged platform before world flags).regs = before.regs := rfl

theorem cmp_has_no_register_write {World : Type} {platform : OperandBus.Platform World}
    {selected : Option Segment} {before after : ArchitecturalState} {width : Width}
    {destination : Operand width} {source : Source width}
    {world finalWorld : World} {beats : List BusAccess.Beat}
    (action : Action platform selected (.alu .cmp width destination source)
      before world beats after finalWorld) : after.regs = before.regs := by
  cases action <;> simp_all [Arithmetic.aluWrites, flagged, OperandBus.refresh]

theorem test_has_no_register_write {World : Type} {platform : OperandBus.Platform World}
    {selected : Option Segment} {before after : ArchitecturalState} {width : Width}
    {destination : Operand width} {source : Source width}
    {world finalWorld : World} {beats : List BusAccess.Beat}
    (action : Action platform selected (.test width destination source)
      before world beats after finalWorld) : after.regs = before.regs := by
  cases action
  rfl

end ArithmeticBus
end SectorLisp.Intel8086

#print axioms SectorLisp.Intel8086.ArithmeticBus.operand_write_preserves_flags
#print axioms SectorLisp.Intel8086.ArithmeticBus.flagged_preserves_registers
#print axioms SectorLisp.Intel8086.ArithmeticBus.cmp_has_no_register_write
#print axioms SectorLisp.Intel8086.ArithmeticBus.test_has_no_register_write
