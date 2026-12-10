import SectorLisp.Intel8086.OperandBus
import SectorLisp.Intel8086.ControlFlow

namespace SectorLisp.Intel8086
namespace JumpBus

/-- Intel1979 printed2-45. Near indirect JMP reads the actual operand;
far indirect reads the pointer's first/second words in the stated order.
The original pointer address is retained even with a CS override. This is
the narrative-order source profile, not a certificate of every silicon
dummy cycle. There is no stack write, chosen destination or handler premise. -/
inductive SourceProfile where
  | literalNarrative

def profile : SourceProfile := .literalNarrative

inductive Action {World : Type} (platform : OperandBus.Platform World)
    (selected : Option Segment) (nextIP : Word) :
    Instruction → ArchitecturalState → World → List BusAccess.Beat →
      ArchitecturalState → World → Prop where
  | nearRelative (before : ArchitecturalState) (world : World) (displacement : Word) :
      Action platform selected nextIP (.jumpNear (.relative displacement)) before world []
        (SectorLisp.X86.setIp before (nextIP + displacement)) world
  | nearIndirect (before : ArchitecturalState) (operand : Operand .word) (value : Word)
      (world afterRead : World) (beats : List BusAccess.Beat)
      (read : OperandBus.Read platform before (OperandBus.freeze before selected operand)
        value world beats afterRead) :
      Action platform selected nextIP (.jumpNear (.indirect operand)) before world beats
        (SectorLisp.X86.setIp (OperandBus.refresh platform before afterRead) value) afterRead
  | farImmediate (before : ArchitecturalState) (world : World) (offset segment : Word) :
      Action platform selected nextIP (.jumpFar (.immediate offset segment)) before world []
        (ControlFlow.jumpFarData before offset segment) world
  | farIndirect (before : ArchitecturalState) (pointer : EA16) (offset segment : Word)
      (world offsetWorld finalWorld : World) (offsetBeats segmentBeats : List BusAccess.Beat)
      (offsetRead : BusAccess.ReadWord platform.bus world
        (.memory (operandAddress before selected pointer)) offset offsetBeats offsetWorld)
      (segmentRead : BusAccess.ReadWord platform.bus offsetWorld
        (.memory (operandAddress before selected pointer + 2)) segment segmentBeats finalWorld) :
      Action platform selected nextIP (.jumpFar (.indirect pointer)) before world
        (offsetBeats ++ segmentBeats)
        (ControlFlow.jumpFarData (OperandBus.refresh platform before finalWorld) offset segment)
        finalWorld

/-- nextIP comes from the actual decoded length including prefixes. The
full decoder/execution bridge must establish the actual parse; manually
constructing a Decoded record does not establish opcode correspondence. -/
def OfDecoded {World : Type} (platform : OperandBus.Platform World) (selected : Option Segment)
    (decoded : Decoded) (before : ArchitecturalState) (world : World)
    (beats : List BusAccess.Beat) (after : ArchitecturalState) (finalWorld : World) : Prop :=
  Action platform selected (ControlFlow.nextIP before decoded.length)
    decoded.instruction before world beats after finalWorld

theorem action_preserves_registers {World : Type} {platform : OperandBus.Platform World}
    {selected : Option Segment} {nextIP : Word} {instruction : Instruction}
    {before after : ArchitecturalState} {world finalWorld : World} {beats : List BusAccess.Beat}
    (action : Action platform selected nextIP instruction before world beats after finalWorld) :
    after.regs = before.regs := by
  cases action <;> rfl

theorem action_preserves_flags {World : Type} {platform : OperandBus.Platform World}
    {selected : Option Segment} {nextIP : Word} {instruction : Instruction}
    {before after : ArchitecturalState} {world finalWorld : World} {beats : List BusAccess.Beat}
    (action : Action platform selected nextIP instruction before world beats after finalWorld) :
    after.flags = before.flags := by
  cases action <;> rfl

end JumpBus
end SectorLisp.Intel8086

#print axioms SectorLisp.Intel8086.JumpBus.action_preserves_registers
#print axioms SectorLisp.Intel8086.JumpBus.action_preserves_flags
