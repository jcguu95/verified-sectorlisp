import SectorLisp.X86.Core

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

/-- Byte r/m operands use the same architectural effective addresses as word
operands; register encodings select AL..BH instead of AX..DI. -/
inductive ByteLocation where
  | reg : ByteReg → ByteLocation
  | memory : EffectiveAddress → ByteLocation
  deriving DecidableEq, Repr

def readByteLocation (st : State) : ByteLocation → Byte
  | .reg register => readByteReg st register
  | .memory address => st.memory
      (physical (st.segments address.segment) (effectiveOffset st address))

def writeByteLocation (st : State) : ByteLocation → Byte → State
  | .reg register,value => writeByteReg st register value
  | .memory address,value => setMemory st (storeByte st.memory
      (physical (st.segments address.segment) (effectiveOffset st address)) value)

def decodeByteRM (modrm : Nat) (tail : List Nat) : Option (ByteLocation × Nat) :=
  if modrm ≥ 256 then none else
  if modrm/64=3 then some (.reg (byteRegOfCode modrm),0) else do
    let (operand,extra) ← decodeRM modrm tail
    match operand with
    | .memory address => pure (.memory address,extra)
    | .reg _ => none

def byteMoveData (st : State) (destination : ByteLocation) (source : Byte) : State :=
  writeByteLocation st destination source

/-- Byte ADD and CMP retain the same defined flag rules for register and
memory operands. CMP performs no write; other actions write only their actual
destination. No heap or Lisp postcondition is embedded in the operation. -/
def byteLocationAluData (st : State) (operation : ByteAluOperation)
    (destination : ByteLocation) (source : Byte) : State :=
  let old := readByteLocation st destination
  let changed := if operation = .cmp then st else
    writeByteLocation st destination (byteAluResult operation old source)
  setFlags changed (byteAluFlags operation old source st.flags)

theorem readByteLocation_write_same (st : State) (location : ByteLocation) (value : Byte) :
    readByteLocation (writeByteLocation st location value) location = value := by
  cases location with
  | reg register => exact readByteReg_write_same _ _ _
  | memory address => simp [readByteLocation,writeByteLocation,setMemory,storeByte,effectiveOffset]

theorem byteMoveData_flags (st : State) (location : ByteLocation) (value : Byte) :
    (byteMoveData st location value).flags = st.flags := by
  cases location <;> rfl

theorem byteMoveData_segments (st : State) (location : ByteLocation) (value : Byte) :
    (byteMoveData st location value).segments = st.segments := by
  cases location <;> rfl

theorem byteMoveData_ip (st : State) (location : ByteLocation) (value : Byte) :
    (byteMoveData st location value).ip = st.ip := by
  cases location <;> rfl

theorem byteMoveData_memory_frame (st : State) (location : ByteLocation) (value : Byte)
    {p : Address} (apart : ∀ address, location = .memory address →
      p ≠ physical (st.segments address.segment) (effectiveOffset st address)) :
    (byteMoveData st location value).memory p = st.memory p := by
  cases location with
  | reg register => rfl
  | memory address =>
    simp only [byteMoveData,writeByteLocation,setMemory,storeByte,if_neg (apart address rfl)]

theorem byteLocationAluData_cmp_frame (st : State) (location : ByteLocation) (source : Byte) :
    (byteLocationAluData st .cmp location source).regs = st.regs ∧
    (byteLocationAluData st .cmp location source).memory = st.memory ∧
    (byteLocationAluData st .cmp location source).segments = st.segments ∧
    (byteLocationAluData st .cmp location source).ip = st.ip := ⟨rfl,rfl,rfl,rfl⟩

theorem byteLocationAluData_control (st : State) (operation : ByteAluOperation)
    (location : ByteLocation) (source : Byte) :
    (byteLocationAluData st operation location source).flags.direction = st.flags.direction ∧
    (byteLocationAluData st operation location source).flags.interrupt = st.flags.interrupt ∧
    (byteLocationAluData st operation location source).flags.trap = st.flags.trap := ⟨rfl,rfl,rfl⟩

/-- BX=2 supplies the actual zero byte used by GetToken's terminating store.
GC preserves BX; proving a cached keyboard meaning for BP is separate. -/
theorem byte_bh_zero {st : State} (bx : st.regs .bx = 2) : readByteReg st .bh = 0 := by
  change BitVec.ofNat 8 ((st.regs .bx).toNat/256) = 0
  rw [bx]
  decide

end SectorLisp.X86

#print axioms SectorLisp.X86.readByteLocation_write_same
#print axioms SectorLisp.X86.byteMoveData_flags
#print axioms SectorLisp.X86.byteMoveData_segments
#print axioms SectorLisp.X86.byteMoveData_ip
#print axioms SectorLisp.X86.byteMoveData_memory_frame
#print axioms SectorLisp.X86.byteLocationAluData_cmp_frame
#print axioms SectorLisp.X86.byteLocationAluData_control
#print axioms SectorLisp.X86.byte_bh_zero
