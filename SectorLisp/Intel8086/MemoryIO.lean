import SectorLisp.Intel8086.Instruction

namespace SectorLisp.Intel8086

/-- All 8086 ModR/M address sums are computed modulo 16 bits. LEA uses
this offset, without translating a segment or reading memory. -/
def effectiveOffset (st : ArchitecturalState) (address : EA16) : Word :=
  let base := match address.form with
    | .bxsi => st.regs .bx + st.regs .si
    | .bxdi => st.regs .bx + st.regs .di
    | .bpsi => st.regs .bp + st.regs .si
    | .bpdi => st.regs .bp + st.regs .di
    | .si => st.regs .si
    | .di => st.regs .di
    | .bp => st.regs .bp
    | .bx => st.regs .bx
    | .direct => 0
  base + address.displacement

/-- A selected segment override is an explicit input. Deciding among raw
duplicate/conflicting prefixes is a separate decoder/specification duty. -/
def operandAddress (st : ArchitecturalState) (override : Option Segment)
    (address : EA16) : Address :=
  SectorLisp.X86.physical
    (st.segments (override.getD address.defaultSegment)) (effectiveOffset st address)

/-- Ordinary-RAM operand adapters. These do not assert that device-mapped
reads are pure: the complete bus layer must mediate those effects separately.
Word adapters use consecutive 20-bit physical byte addresses. -/
def readRAM : (width : Width) → ArchitecturalState → Option Segment →
    Operand width → Value width
  | .byte, st, _, .reg register => SectorLisp.X86.readByteReg st register
  | .word, st, _, .reg register => st.regs register
  | .byte, st, override, .mem address => st.memory (operandAddress st override address)
  | .word, st, override, .mem address =>
      SectorLisp.X86.read16 st.memory (operandAddress st override address)

def writeRAM : (width : Width) → ArchitecturalState → Option Segment →
    Operand width → Value width → ArchitecturalState
  | .byte, st, _, .reg register, value => SectorLisp.X86.writeByteReg st register value
  | .word, st, _, .reg register, value => SectorLisp.X86.setReg st register value
  | .byte, st, override, .mem address, value =>
      {st with memory := (SectorLisp.X86.storeByte st.memory
        (operandAddress st override address) value)}
  | .word, st, override, .mem address, value =>
      {st with memory := (SectorLisp.X86.write16 st.memory
        (operandAddress st override address) value)}

def readSource (width : Width) (st : ArchitecturalState) (override : Option Segment) :
    Source width → Value width
  | .operand operand => readRAM width st override operand
  | .immediate value => value

/-- Port addresses have no segment component. An immediate port is an
unsigned 8-bit address; the DX form uses all sixteen bits. Printed 2-16. -/
def portAddress (st : ArchitecturalState) : Port → PortAddress
  | .immediate number => BitVec.ofNat 16 number.toNat
  | .dx => st.regs .dx

def readAccumulator : (width : Width) → ArchitecturalState → Value width
  | .byte, st => SectorLisp.X86.readByteReg st .al
  | .word, st => st.regs .ax

def writeAccumulator : (width : Width) → ArchitecturalState →
    Value width → ArchitecturalState
  | .byte, st, value => SectorLisp.X86.writeByteReg st .al value
  | .word, st, value => SectorLisp.X86.setReg st .ax value

/-- Logical port transfers record actual supplied/read or written values.
Aligned/unaligned physical bus cycles are not silently conflated with these
instruction-level events; a later bus relation must refine the events. -/
inductive PortEvent where
  | input (width : Width) (port : PortAddress) (value : Value width)
  | output (width : Width) (port : PortAddress) (value : Value width)

/-- Input values come from the explicit environment event. OUT emits the
actual accumulator. Neither instruction advances IP in this data layer. -/
inductive PortInstructionAction : Instruction → ArchitecturalState →
    PortEvent → ArchitecturalState → Prop where
  | input (width : Width) (port : Port) (value : Value width) (st : ArchitecturalState) :
      PortInstructionAction (.input width port) st
        (.input width (portAddress st port) value) (writeAccumulator width st value)
  | output (width : Width) (port : Port) (st : ArchitecturalState) :
      PortInstructionAction (.output width port) st
        (.output width (portAddress st port) (readAccumulator width st)) st

theorem direct_effective_offset (st : ArchitecturalState) (displacement : Word)
    (encoding : DisplacementEncoding) :
    effectiveOffset st ⟨.direct, displacement, encoding⟩ = displacement := by
  simp [effectiveOffset]

theorem port_dx (st : ArchitecturalState) : portAddress st .dx = st.regs .dx := rfl

theorem port_immediate (st : ArchitecturalState) (number : Byte) :
    portAddress st (.immediate number) = BitVec.ofNat 16 number.toNat := rfl

theorem writeRAM_control (width : Width) (st : ArchitecturalState)
    (override : Option Segment) (operand : Operand width) (value : Value width) :
    (writeRAM width st override operand value).segments = st.segments ∧
    (writeRAM width st override operand value).ip = st.ip ∧
    (writeRAM width st override operand value).flags = st.flags := by
  cases width <;> cases operand <;> exact ⟨rfl, rfl, rfl⟩

theorem writeAccumulator_frame (width : Width) (st : ArchitecturalState)
    (value : Value width) :
    (writeAccumulator width st value).memory = st.memory ∧
    (writeAccumulator width st value).segments = st.segments ∧
    (writeAccumulator width st value).ip = st.ip ∧
    (writeAccumulator width st value).flags = st.flags := by
  cases width <;> exact ⟨rfl, rfl, rfl, rfl⟩

end SectorLisp.Intel8086

#print axioms SectorLisp.Intel8086.direct_effective_offset
#print axioms SectorLisp.Intel8086.port_dx
#print axioms SectorLisp.Intel8086.port_immediate
#print axioms SectorLisp.Intel8086.writeRAM_control
#print axioms SectorLisp.Intel8086.writeAccumulator_frame
