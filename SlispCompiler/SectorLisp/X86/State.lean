import Std

namespace SectorLisp.X86

abbrev Word := BitVec 16
abbrev Byte := BitVec 8
abbrev Address := BitVec 20
abbrev Memory := Address → Byte

/-- Encoding order of the 8086 word-register fields. -/
inductive Reg where
  | ax | cx | dx | bx | sp | bp | si | di
  deriving DecidableEq, Repr

inductive Segment where
  | es | cs | ss | ds
  deriving DecidableEq, Repr

structure Flags where
  carry : Bool
  parity : Bool
  auxiliary : Bool
  zero : Bool
  sign : Bool
  overflow : Bool
  direction : Bool
  interrupt : Bool
  trap : Bool
  deriving DecidableEq, Repr

/-- Architectural state; asynchronous interrupts and BIOS services require
explicit environment transitions, rather than hidden Lisp-level effects. -/
structure State where
  regs : Reg → Word
  segments : Segment → Word
  ip : Word
  flags : Flags
  memory : Memory

/-- 8086 segment:offset address with the physical 20-bit bus wrap. -/
def physical (segment offset : Word) : Address :=
  BitVec.ofNat 20 (16 * segment.toNat + offset.toNat)

def read16 (memory : Memory) (address : Address) : Word :=
  BitVec.ofNat 16 ((memory address).toNat + 256 * (memory (address + 1)).toNat)

def storeByte (memory : Memory) (address : Address) (value : Byte) : Memory :=
  fun p => if p = address then value else memory p

/-- Little-endian word transfer at consecutive physical byte addresses. Bounds
excluding unsupported wrap/segment-boundary cases belong to procedure contracts. -/
def write16 (memory : Memory) (address : Address) (value : Word) : Memory :=
  storeByte (storeByte memory address (BitVec.ofNat 8 value.toNat))
    (address + 1) (BitVec.ofNat 8 (value.toNat / 256))

def setReg (st : State) (reg : Reg) (value : Word) : State :=
  {st with regs := fun r => if r = reg then value else st.regs r}

def setIp (st : State) (value : Word) : State := {st with ip := value}

def setMemory (st : State) (memory : Memory) : State := {st with memory := memory}

def loadWord (st : State) (segment : Segment) (offset : Word) : Word :=
  read16 st.memory (physical (st.segments segment) offset)

def storeWord (st : State) (segment : Segment) (offset value : Word) : State :=
  setMemory st (write16 st.memory (physical (st.segments segment) offset) value)

theorem setReg_same (st : State) (r : Reg) (v : Word) : (setReg st r v).regs r = v := by
  simp [setReg]

theorem setReg_other (st : State) (r q : Reg) (v : Word) (different : q ≠ r) :
    (setReg st r v).regs q = st.regs q := by simp [setReg, different]

theorem setReg_flags (st : State) (r : Reg) (v : Word) : (setReg st r v).flags = st.flags := rfl

theorem storeWord_flags (st : State) (segment : Segment) (offset value : Word) :
    (storeWord st segment offset value).flags = st.flags := rfl

theorem storeWord_regs (st : State) (segment : Segment) (offset value : Word) :
    (storeWord st segment offset value).regs = st.regs := rfl

theorem physical_zero (offset : Word) : physical 0 offset = BitVec.ofNat 20 offset.toNat := by
  simp [physical]

end SectorLisp.X86

#print axioms SectorLisp.X86.setReg_same
#print axioms SectorLisp.X86.setReg_other
#print axioms SectorLisp.X86.setReg_flags
#print axioms SectorLisp.X86.storeWord_flags
#print axioms SectorLisp.X86.storeWord_regs
#print axioms SectorLisp.X86.physical_zero
