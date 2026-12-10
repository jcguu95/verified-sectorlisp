import SectorLisp.X86.Core

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

def flagBit (word : Word) (bit : Nat) : Bool := word.toNat / 2^bit % 2 == 1

/-- Only the nine documented 8086 flags are represented. Reserved/undefined
bits in a memory flag image are not assigned architectural meanings. -/
def flagsOfWord (word : Word) : Flags :=
  ⟨flagBit word 0,flagBit word 2,flagBit word 4,flagBit word 6,
    flagBit word 7,flagBit word 11,flagBit word 10,flagBit word 9,flagBit word 8⟩

def FlagsImage (flags : Flags) (word : Word) : Prop := flagsOfWord word = flags

/-- A canonical witness of the defined flag bits. It establishes model
inhabitance; an actual INT may save any image satisfying FlagsImage, and no
proof may infer that a physical CPU always stores these reserved-bit values. -/
def encodeFlags (flags : Flags) : Word :=
  BitVec.ofNat 16 (flags.carry.toNat + 4*flags.parity.toNat +
    16*flags.auxiliary.toNat + 64*flags.zero.toNat + 128*flags.sign.toNat +
    2048*flags.overflow.toNat + 1024*flags.direction.toNat +
    512*flags.interrupt.toNat + 256*flags.trap.toNat)

theorem flags_encode_decode (flags : Flags) : FlagsImage flags (encodeFlags flags) := by
  unfold FlagsImage
  cases flags with
  | mk carry parity auxiliary zero sign overflow direction interrupt trap =>
    cases carry <;> cases parity <;> cases auxiliary <;> cases zero <;>
      cases sign <;> cases overflow <;> cases direction <;> cases interrupt <;>
      cases trap <;> decide

def interruptVectorAddress (vector : Byte) : Address := BitVec.ofNat 20 (4*vector.toNat)

/-- Architectural data action of an uninterrupted software INT. FLAGS, old
CS and following IP are genuinely stored in that order. The CS vector word is
read after the first two stores, and IP after the third, matching the manual's
ordering even before procedure contracts establish stack/vector disjointness.
The image predicate is supplied by the architectural transition relation. -/
def interruptData (st : State) (vector : Byte) (length : Nat) (image : Word) : State :=
  let sp2 := st.regs .sp-BitVec.ofNat 16 2
  let sp4 := st.regs .sp-BitVec.ofNat 16 4
  let sp6 := st.regs .sp-BitVec.ofNat 16 6
  let flagsWritten := write16 st.memory (physical (st.segments .ss) sp2) image
  let csWritten := write16 flagsWritten (physical (st.segments .ss) sp4) (st.segments .cs)
  let targetCs := read16 csWritten (interruptVectorAddress vector+2)
  let ipWritten := write16 csWritten (physical (st.segments .ss) sp6)
    (st.ip+BitVec.ofNat 16 length)
  {st with
    regs := fun reg => if reg=.sp then sp6 else st.regs reg
    segments := fun segment => if segment=.cs then targetCs else st.segments segment
    ip := read16 ipWritten (interruptVectorAddress vector)
    flags := {st.flags with interrupt := false,trap := false}
    memory := ipWritten}

/-- IRET reads the actual saved IP, CS and flag image before increasing SP by
six. Word-transfer bounds are procedure/environment obligations, as for RET. -/
def iretData (st : State) : State :=
  let ip := loadWord st .ss (st.regs .sp)
  let cs := loadWord st .ss (st.regs .sp+BitVec.ofNat 16 2)
  let flags := loadWord st .ss (st.regs .sp+BitVec.ofNat 16 4)
  {st with
    regs := fun reg => if reg=.sp then st.regs .sp+BitVec.ofNat 16 6 else st.regs reg
    segments := fun segment => if segment=.cs then cs else st.segments segment
    ip := ip
    flags := flagsOfWord flags}

theorem interruptData_sp (st : State) (vector : Byte) (length : Nat) (image : Word) :
    (interruptData st vector length image).regs .sp = st.regs .sp-BitVec.ofNat 16 6 := rfl

theorem interruptData_register_frame (st : State) (vector : Byte) (length : Nat) (image : Word)
    (reg : Reg) (apart : reg ≠ .sp) :
    (interruptData st vector length image).regs reg = st.regs reg := by
  change (if reg=.sp then _ else st.regs reg) = _
  rw [if_neg apart]

theorem interruptData_ss (st : State) (vector : Byte) (length : Nat) (image : Word) :
    (interruptData st vector length image).segments .ss = st.segments .ss := rfl

theorem interruptData_control (st : State) (vector : Byte) (length : Nat) (image : Word) :
    (interruptData st vector length image).flags.interrupt = false ∧
    (interruptData st vector length image).flags.trap = false ∧
    (interruptData st vector length image).flags.direction = st.flags.direction := ⟨rfl,rfl,rfl⟩

theorem interruptData_memory (st : State) (vector : Byte) (length : Nat) (image : Word) :
    (interruptData st vector length image).memory =
      write16 (write16 (write16 st.memory
        (physical (st.segments .ss) (st.regs .sp-BitVec.ofNat 16 2)) image)
        (physical (st.segments .ss) (st.regs .sp-BitVec.ofNat 16 4)) (st.segments .cs))
        (physical (st.segments .ss) (st.regs .sp-BitVec.ofNat 16 6))
        (st.ip+BitVec.ofNat 16 length) := rfl

theorem iretData_return_words (st : State) :
    (iretData st).ip = loadWord st .ss (st.regs .sp) ∧
    (iretData st).segments .cs = loadWord st .ss (st.regs .sp+BitVec.ofNat 16 2) ∧
    (iretData st).flags = flagsOfWord (loadWord st .ss (st.regs .sp+BitVec.ofNat 16 4)) ∧
    (iretData st).regs .sp = st.regs .sp+BitVec.ofNat 16 6 := ⟨rfl,rfl,rfl,rfl⟩

theorem iretData_memory (st : State) : (iretData st).memory = st.memory := rfl

end SectorLisp.X86

#print axioms SectorLisp.X86.flags_encode_decode
#print axioms SectorLisp.X86.interruptData_sp
#print axioms SectorLisp.X86.interruptData_register_frame
#print axioms SectorLisp.X86.interruptData_ss
#print axioms SectorLisp.X86.interruptData_control
#print axioms SectorLisp.X86.interruptData_memory
#print axioms SectorLisp.X86.iretData_return_words
#print axioms SectorLisp.X86.iretData_memory
