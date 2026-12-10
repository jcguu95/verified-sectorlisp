import SectorLisp.Intel8086.Instruction

namespace SectorLisp.Intel8086.RegisterTransfer

/-- Register-only forms, before any memory/bus layer. Source values are read
from the same actual incoming state, including overlapping AL/AH operands. -/
def readRegister : (width : Width) → ArchitecturalState → Register width → Value width
  | .byte, st, register => SectorLisp.X86.readByteReg st register
  | .word, st, register => st.regs register

def writeRegister : (width : Width) → ArchitecturalState → Register width →
    Value width → ArchitecturalState
  | .byte, st, register, value => SectorLisp.X86.writeByteReg st register value
  | .word, st, register, value => SectorLisp.X86.setReg st register value

def movData (width : Width) (st : ArchitecturalState)
    (destination : Register width) (source : Value width) : ArchitecturalState :=
  writeRegister width st destination source

def xchgData (width : Width) (st : ArchitecturalState)
    (left right : Register width) : ArchitecturalState :=
  let oldLeft := readRegister width st left
  let oldRight := readRegister width st right
  writeRegister width (writeRegister width st left oldRight) right oldLeft

/-- MOV from a segment register has a 16-bit destination. MOV to a segment
register changes only that segment in this data kernel; interrupt-recognition
shadow and any CS/prefetch issue belong to the machine control layer.
No modern MOV-to-CS prohibition is silently inserted into the 1979 model. -/
def movFromSegmentData (st : ArchitecturalState) (destination : Reg)
    (source : Segment) : ArchitecturalState :=
  SectorLisp.X86.setReg st destination (st.segments source)

def movToSegmentData (st : ArchitecturalState) (destination : Segment)
    (source : Word) : ArchitecturalState :=
  {st with segments := fun segment => if segment = destination then source else st.segments segment}

def segmentLoadRequestsRecognitionDelay : Bool := true

theorem registerWrite_frame (width : Width) (st : ArchitecturalState)
    (destination : Register width) (value : Value width) :
    (writeRegister width st destination value).memory = st.memory ∧
    (writeRegister width st destination value).segments = st.segments ∧
    (writeRegister width st destination value).flags = st.flags ∧
    (writeRegister width st destination value).ip = st.ip := by
  cases width <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem xchgData_frame (width : Width) (st : ArchitecturalState)
    (left right : Register width) :
    (xchgData width st left right).memory = st.memory ∧
    (xchgData width st left right).segments = st.segments ∧
    (xchgData width st left right).flags = st.flags ∧
    (xchgData width st left right).ip = st.ip := by
  cases width <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem movToSegmentData_frame (st : ArchitecturalState) (destination : Segment)
    (source : Word) :
    (movToSegmentData st destination source).memory = st.memory ∧
    (movToSegmentData st destination source).regs = st.regs ∧
    (movToSegmentData st destination source).flags = st.flags ∧
    (movToSegmentData st destination source).ip = st.ip := ⟨rfl,rfl,rfl,rfl⟩

end SectorLisp.Intel8086.RegisterTransfer

#print axioms SectorLisp.Intel8086.RegisterTransfer.registerWrite_frame
#print axioms SectorLisp.Intel8086.RegisterTransfer.xchgData_frame
#print axioms SectorLisp.Intel8086.RegisterTransfer.movToSegmentData_frame
