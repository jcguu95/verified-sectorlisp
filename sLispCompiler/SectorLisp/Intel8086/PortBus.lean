import SectorLisp.Intel8086.OperandBus

namespace SectorLisp.Intel8086.PortBus

open BusAccess OperandBus

/-- Printed2-16 and2-32: immed8 ports zero-extend to16 bits; variable ports
come from original DX. The I/O target never receives a memory segment base.
Alignment splitting is the shared BusAccess kernel, not a pure RAM access. -/
def target (before : ArchitecturalState) (port : Port) : Target :=
  .io (portAddress before port)

inductive Action {World : Type} (platform : Platform World) :
    Instruction → ArchitecturalState → World → List Beat →
      ArchitecturalState → World → Prop where
  | inputByte (before : ArchitecturalState) (port : Port) (value : Byte)
      (world after : World)
      (response : platform.bus.step world (.readByte (target before port) value) after) :
      Action platform (.input .byte port) before world [.readByte (target before port) value]
        (writeAccumulator .byte (refresh platform before after) value) after
  | inputWord (before : ArchitecturalState) (port : Port) (value : Word)
      (world after : World) (beats : List Beat)
      (response : ReadWord platform.bus world (target before port) value beats after) :
      Action platform (.input .word port) before world beats
        (writeAccumulator .word (refresh platform before after) value) after
  | outputByte (before : ArchitecturalState) (port : Port) (world after : World)
      (response : platform.bus.step world
        (.writeByte (target before port) (readAccumulator .byte before)) after) :
      Action platform (.output .byte port) before world
        [.writeByte (target before port) (readAccumulator .byte before)]
        (refresh platform before after) after
  | outputWord (before : ArchitecturalState) (port : Port) (world after : World)
      (beats : List Beat)
      (response : WriteWord platform.bus world (target before port)
        (readAccumulator .word before) beats after) :
      Action platform (.output .word port) before world beats
        (refresh platform before after) after

/-- The decoded instruction fixes width and port selector. Default IPadvance,
prefix assessment, device availability and bus arbitration are not assumed
by this data relation; the root controller binds them separately. -/
def OfDecoded {World : Type} (platform : Platform World) (decoded : Decoded)
    (before : ArchitecturalState) (world : World) (beats : List Beat)
    (after : ArchitecturalState) (finalWorld : World) : Prop :=
  Action platform decoded.instruction before world beats after finalWorld

theorem immediate_target (before : ArchitecturalState) (number : Byte) :
    target before (.immediate number) = .io (BitVec.ofNat 16 number.toNat) := rfl

theorem dx_target (before : ArchitecturalState) :
    target before .dx = .io (before.regs .dx) := rfl

end SectorLisp.Intel8086.PortBus

#print axioms SectorLisp.Intel8086.PortBus.immediate_target
#print axioms SectorLisp.Intel8086.PortBus.dx_target
