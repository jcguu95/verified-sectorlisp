import SectorLisp.Intel8086.MemoryIO
import SectorLisp.Intel8086.BusAccess

namespace SectorLisp.Intel8086
namespace OperandBus

/-- An operand location is resolved once from the instruction's original
registers/segments. XCHG BX,[BX], for example, must not recompute its address
after writing BX. This record is a data location, not an expected endpoint. -/
inductive Location : Width → Type where
  | reg (register : Register width) : Location width
  | memory (address : Address) : Location width

def freeze (before : ArchitecturalState) (selected : Option Segment) :
    Operand width → Location width
  | .reg register => .reg register
  | .mem address => .memory (operandAddress before selected address)

/-- The platform supplies a RAM projection and an explicit stateful bus
relation. A complete CPU transition keeps its architectural RAM snapshot
consistent with this projection; memory-mapped device read values come from
the bus, rather than an unconditional read of the RAM snapshot. -/
structure Platform (World : Type) where
  bus : BusAccess.Interface World
  ram : World → Memory

def refresh {World : Type} (platform : Platform World) (st : ArchitecturalState)
    (world : World) : ArchitecturalState := { st with memory := platform.ram world }

/-- Register reads use the frozen pre-instruction register state even when
another operand's device read has already updated the external world. -/
inductive Read {World : Type} (platform : Platform World) (before : ArchitecturalState) :
    {width : Width} → Location width → Value width → World → List BusAccess.Beat → World → Prop where
  | byteRegister (register : ByteReg) (world : World) :
      Read platform before (width := .byte) (.reg register) (SectorLisp.X86.readByteReg before register)
        world [] world
  | wordRegister (register : Reg) (world : World) :
      Read platform before (width := .word) (.reg register) (before.regs register) world [] world
  | byteMemory (address : Address) (value : Byte) (world after : World)
      (response : platform.bus.step world (.readByte (.memory address) value) after) :
      Read platform before (width := .byte) (.memory address) value world [.readByte (.memory address) value] after
  | wordMemory (address : Address) (value : Word) (world after : World)
      (beats : List BusAccess.Beat)
      (response : BusAccess.ReadWord platform.bus world (.memory address) value beats after) :
      Read platform before (width := .word) (.memory address) value world beats after

/-- The caller passes an already frozen destination. World changes are
supplied by actual bus writes; only RAM is refreshed from the world. -/
inductive Write {World : Type} (platform : Platform World) (st : ArchitecturalState) :
    {width : Width} → Location width → Value width → World →
      List BusAccess.Beat → ArchitecturalState → World → Prop where
  | byteRegister (register : ByteReg) (value : Byte) (world : World) :
      Write platform st (width := .byte) (.reg register) value world []
        (SectorLisp.X86.writeByteReg st register value) world
  | wordRegister (register : Reg) (value : Word) (world : World) :
      Write platform st (width := .word) (.reg register) value world [] (SectorLisp.X86.setReg st register value) world
  | byteMemory (address : Address) (value : Byte) (world after : World)
      (response : platform.bus.step world (.writeByte (.memory address) value) after) :
      Write platform st (width := .byte) (.memory address) value world [.writeByte (.memory address) value]
        (refresh platform st after) after
  | wordMemory (address : Address) (value : Word) (world after : World)
      (beats : List BusAccess.Beat)
      (response : BusAccess.WriteWord platform.bus world (.memory address) value beats after) :
      Write platform st (width := .word) (.memory address) value world beats (refresh platform st after) after

def ramPlatform : Platform Memory := ⟨BusAccess.ramInterface, id⟩

theorem freeze_register (st : ArchitecturalState) (selected : Option Segment)
    (register : Register width) : freeze st selected (.reg register) = .reg register := rfl

theorem freeze_memory (st : ArchitecturalState) (selected : Option Segment) (address : EA16) :
    freeze st selected (.mem address : Operand width) =
      .memory (operandAddress st selected address) := rfl

theorem refresh_control {World : Type} (platform : Platform World)
    (st : ArchitecturalState) (world : World) :
    (refresh platform st world).regs = st.regs ∧
    (refresh platform st world).segments = st.segments ∧
    (refresh platform st world).ip = st.ip ∧
    (refresh platform st world).flags = st.flags := ⟨rfl, rfl, rfl, rfl⟩

theorem word_write_control {World : Type} {platform : Platform World}
    {st after : ArchitecturalState} {location : Location .word} {value : Word}
    {world finalWorld : World} {beats : List BusAccess.Beat}
    (write : Write platform st location value world beats after finalWorld) :
    after.flags = st.flags ∧ after.segments = st.segments ∧ after.ip = st.ip := by
  cases write <;> exact ⟨rfl, rfl, rfl⟩

end OperandBus
end SectorLisp.Intel8086

#print axioms SectorLisp.Intel8086.OperandBus.freeze_register
#print axioms SectorLisp.Intel8086.OperandBus.freeze_memory
#print axioms SectorLisp.Intel8086.OperandBus.refresh_control
#print axioms SectorLisp.Intel8086.OperandBus.word_write_control
