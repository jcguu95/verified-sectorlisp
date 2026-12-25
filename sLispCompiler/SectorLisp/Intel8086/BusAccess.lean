import SectorLisp.Intel8086.State

namespace SectorLisp.Intel8086
namespace BusAccess

/-- Memory and I/O use distinct address spaces. I/O addresses do not acquire
a segment base. Intel1979 printed2-15..17. -/
inductive Target where
  | memory (address : Address)
  | io (address : PortAddress)
  deriving DecidableEq, Repr

def Target.next : Target → Target
  | .memory address => .memory (address + 1)
  | .io address => .io (address + 1)

def Target.aligned : Target → Bool
  | .memory address => decide (address.toNat % 2 = 0)
  | .io address => decide (address.toNat % 2 = 0)

/-- One bus beat, including the actual externally supplied read data. An
aligned 16-bit access is one beat; an odd access has two byte beats. A device
may observe and update state on each beat, including memory-mapped I/O. -/
inductive Beat where
  | readByte (target : Target) (value : Byte)
  | readAlignedWord (target : Target) (value : Word)
  | writeByte (target : Target) (value : Byte)
  | writeAlignedWord (target : Target) (value : Word)

/-- This is an explicit platform/device relation, independent of CPU or Lisp
results. A concrete platform supplies its RAM and device response rules.
Arbitration and bus-cycle timing must gate these beats in the controller. -/
structure Interface (World : Type) where
  step : World → Beat → World → Prop

def joinBytes (low high : Byte) : Word :=
  BitVec.ofNat 16 (low.toNat + 256 * high.toNat)

def lowByte (value : Word) : Byte := BitVec.ofNat 8 value.toNat
def highByte (value : Word) : Byte := BitVec.ofNat 8 (value.toNat / 256)

inductive ReadWord {World : Type} (interface : Interface World) :
    World → Target → Word → List Beat → World → Prop where
  | aligned (before after : World) (target : Target) (value : Word)
      (even : target.aligned = true)
      (response : interface.step before (.readAlignedWord target value) after) :
      ReadWord interface before target value [.readAlignedWord target value] after
  | odd (before middle after : World) (target : Target) (low high : Byte)
      (unaligned : target.aligned = false)
      (first : interface.step before (.readByte target low) middle)
      (second : interface.step middle (.readByte target.next high) after) :
      ReadWord interface before target (joinBytes low high)
        [.readByte target low, .readByte target.next high] after

inductive WriteWord {World : Type} (interface : Interface World) :
    World → Target → Word → List Beat → World → Prop where
  | aligned (before after : World) (target : Target) (value : Word)
      (even : target.aligned = true)
      (response : interface.step before (.writeAlignedWord target value) after) :
      WriteWord interface before target value [.writeAlignedWord target value] after
  | odd (before middle after : World) (target : Target) (value : Word)
      (unaligned : target.aligned = false)
      (first : interface.step before (.writeByte target (lowByte value)) middle)
      (second : interface.step middle (.writeByte target.next (highByte value)) after) :
      WriteWord interface before target value
        [.writeByte target (lowByte value), .writeByte target.next (highByte value)] after

/-- A RAM-only platform instance. It deliberately provides no I/O service:
the general CPU model uses Interface, not an assumed pure-memory device. -/
inductive RamStep : Memory → Beat → Memory → Prop where
  | readByte (memory : Memory) (address : Address) :
      RamStep memory (.readByte (.memory address) (memory address)) memory
  | readWord (memory : Memory) (address : Address) :
      RamStep memory (.readAlignedWord (.memory address) (SectorLisp.X86.read16 memory address)) memory
  | writeByte (memory : Memory) (address : Address) (value : Byte) :
      RamStep memory (.writeByte (.memory address) value)
        (SectorLisp.X86.storeByte memory address value)
  | writeWord (memory : Memory) (address : Address) (value : Word) :
      RamStep memory (.writeAlignedWord (.memory address) value)
        (SectorLisp.X86.write16 memory address value)

def ramInterface : Interface Memory := ⟨RamStep⟩

theorem read_beat_count {World : Type} {interface : Interface World}
    {before after : World} {target : Target} {value : Word} {beats : List Beat}
    (read : ReadWord interface before target value beats after) :
    beats.length = 1 ∨ beats.length = 2 := by
  cases read <;> simp

theorem write_beat_count {World : Type} {interface : Interface World}
    {before after : World} {target : Target} {value : Word} {beats : List Beat}
    (write : WriteWord interface before target value beats after) :
    beats.length = 1 ∨ beats.length = 2 := by
  cases write <;> simp

theorem io_next_unsegmented (address : PortAddress) :
    (Target.io address).next = .io (address + 1) := rfl

theorem ram_byte_read_preserves_memory {before after : Memory}
    {target : Target} {value : Byte} (read : RamStep before (.readByte target value) after) :
    after = before := by
  cases read
  rfl

theorem ram_word_read_preserves_memory {before after : Memory}
    {target : Target} {value : Word}
    (read : RamStep before (.readAlignedWord target value) after) : after = before := by
  cases read
  rfl

end BusAccess
end SectorLisp.Intel8086

#print axioms SectorLisp.Intel8086.BusAccess.read_beat_count
#print axioms SectorLisp.Intel8086.BusAccess.write_beat_count
#print axioms SectorLisp.Intel8086.BusAccess.io_next_unsegmented
#print axioms SectorLisp.Intel8086.BusAccess.ram_byte_read_preserves_memory
#print axioms SectorLisp.Intel8086.BusAccess.ram_word_read_preserves_memory
