import SectorLisp.Intel8086.OperandBus

namespace SectorLisp.Intel8086.EscapeBus

open BusAccess OperandBus

/-- Printed2-48: ESC carries a six-bit external opcode. Register source codes
are encoding data, not a request to read the corresponding CPU register.
The external processor may capture opcode fetches; no FPU behavior is implied. -/
def externalOperation : Instruction → Option (Fin 64)
  | .escape operation _ => some operation
  | _ => none

def memoryTarget (before : ArchitecturalState) (selected : Option Segment)
    (address : EA16) : Target := .memory (operandAddress before selected address)

inductive Action {World : Type} (platform : Platform World) (selected : Option Segment) :
    Instruction → ArchitecturalState → World → List Beat →
      ArchitecturalState → World → Prop where
  | registerCode (before : ArchitecturalState) (operation : Fin 64)
      (code : Fin 8) (world : World) :
      Action platform selected (.escape operation (.registerCode code))
        before world [] before world
  | memory (before : ArchitecturalState) (operation : Fin 64) (address : EA16)
      (discarded : Word) (world after : World) (beats : List Beat)
      (response : ReadWord platform.bus world (memoryTarget before selected address)
        discarded beats after) :
      Action platform selected (.escape operation (.memory address)) before world beats
        (refresh platform before after) after

/-- A memory operand may expose a real device read and update World/RAM even
though its value is discarded by the CPU. Instruction fetches expose the raw
opcode and register code to external observers in the root bus/queue model.
No additional CPU-register read or coprocessor completion is invented here. -/
def OfDecoded {World : Type} (platform : Platform World) (selected : Option Segment)
    (decoded : Decoded) (before : ArchitecturalState) (world : World)
    (beats : List Beat) (after : ArchitecturalState) (finalWorld : World) : Prop :=
  Action platform selected decoded.instruction before world beats after finalWorld

theorem data_frame {World : Type} {platform : Platform World} {selected : Option Segment}
    {instruction : Instruction} {before after : ArchitecturalState}
    {world finalWorld : World} {beats : List Beat}
    (action : Action platform selected instruction before world beats after finalWorld) :
    after.regs = before.regs ∧ after.segments = before.segments ∧
      after.flags = before.flags ∧ after.ip = before.ip := by
  cases action <;> exact ⟨rfl,rfl,rfl,rfl⟩

end SectorLisp.Intel8086.EscapeBus

#print axioms SectorLisp.Intel8086.EscapeBus.data_frame
