import SectorLisp.Intel8086.FlagsImage
import SectorLisp.Intel8086.InterruptControl

namespace SectorLisp.Intel8086
namespace InterruptEntry

/-- A stack word is stored after the 16-bit SP decrement, using SS. These
are ordinary-RAM actions; device bus effects are not hidden in this function. -/
def pushWord (st : ArchitecturalState) (value : Word) : ArchitecturalState :=
  let sp := st.regs .sp - 2
  SectorLisp.X86.storeWord (SectorLisp.X86.setReg st .sp sp) .ss sp value

def vectorAddress (vector : Byte) : Address := BitVec.ofNat 20 (4 * vector.toNat)

/-- Intel1979 Figure2-29, printed2-26: save the original FLAGS image, clear
IF/TF, push CS then the return IP, and read the vector from physical type*4.
The vector reads use the post-push memory, so stack/vector overlap is not
silently excluded. returnOffset is selected by the instruction/controller,
not by an expected endpoint. Full recognition and bus sequencing are separate. -/
def enterData (st : ArchitecturalState) (vector : Byte)
    (returnOffset flagsImage : Word) : ArchitecturalState :=
  let pushedFlags := pushWord st flagsImage
  let disabled := { pushedFlags with flags :=
    { pushedFlags.flags with interrupt := false, trap := false } }
  let pushedCS := pushWord disabled (st.segments .cs)
  let pushedIP := pushWord pushedCS returnOffset
  let table := vectorAddress vector
  { pushedIP with
    segments := fun segment => if segment = .cs
      then SectorLisp.X86.read16 pushedIP.memory (table + 2)
      else st.segments segment
    ip := SectorLisp.X86.read16 pushedIP.memory table }

def Entry (before : ArchitecturalState) (vector : Byte) (returnOffset : Word)
    (after : ArchitecturalState) : Prop :=
  ∃ image, FlagsImage.Encodes before.flags image ∧
    after = enterData before vector returnOffset image

/-- IRET reads three stack words in IP,CS,FLAGS order, using the original
SS:SP, and advances SP by six. It does not guess the handler's behavior.
Instruction-boundary deferral and queue invalidation are separate obligations. -/
def iretData (st : ArchitecturalState) : ArchitecturalState :=
  let sp := st.regs .sp
  let targetIP := SectorLisp.X86.loadWord st .ss sp
  let targetCS := SectorLisp.X86.loadWord st .ss (sp + 2)
  let image := SectorLisp.X86.loadWord st .ss (sp + 4)
  let advanced := SectorLisp.X86.setReg st .sp (sp + 6)
  { advanced with
    ip := targetIP
    segments := fun segment => if segment = .cs then targetCS else st.segments segment
    flags := FlagsImage.decode image }

theorem enter_clears_control (st : ArchitecturalState) (vector : Byte)
    (returnOffset image : Word) :
    (enterData st vector returnOffset image).flags.interrupt = false ∧
    (enterData st vector returnOffset image).flags.trap = false := ⟨rfl, rfl⟩

theorem enter_preserves_direction (st : ArchitecturalState) (vector : Byte)
    (returnOffset image : Word) :
    (enterData st vector returnOffset image).flags.direction = st.flags.direction := rfl

theorem enter_stack_three_words (st : ArchitecturalState) (vector : Byte)
    (returnOffset image : Word) :
    (enterData st vector returnOffset image).regs .sp = ((st.regs .sp - 2) - 2) - 2 := rfl

theorem enter_register_frame (st : ArchitecturalState) (vector : Byte)
    (returnOffset image : Word) (reg : Reg) (different : reg ≠ .sp) :
    (enterData st vector returnOffset image).regs reg = st.regs reg := by
  simp [enterData, pushWord, SectorLisp.X86.storeWord, SectorLisp.X86.setMemory,
    SectorLisp.X86.setReg, different]

theorem enter_segment_frame (st : ArchitecturalState) (vector : Byte)
    (returnOffset image : Word) (segment : Segment) (different : segment ≠ .cs) :
    (enterData st vector returnOffset image).segments segment = st.segments segment := by
  simp [enterData, different]

theorem iret_stack_three_words (st : ArchitecturalState) :
    (iretData st).regs .sp = st.regs .sp + 6 := rfl

theorem iret_memory_frame (st : ArchitecturalState) :
    (iretData st).memory = st.memory := rfl

theorem iret_restores_image (st : ArchitecturalState) :
    (iretData st).flags =
      FlagsImage.decode (SectorLisp.X86.loadWord st .ss (st.regs .sp + 4)) := rfl

theorem iret_register_frame (st : ArchitecturalState) (reg : Reg)
    (different : reg ≠ .sp) : (iretData st).regs reg = st.regs reg := by
  simp [iretData, SectorLisp.X86.setReg, different]

end InterruptEntry
end SectorLisp.Intel8086

#print axioms SectorLisp.Intel8086.InterruptEntry.enter_clears_control
#print axioms SectorLisp.Intel8086.InterruptEntry.enter_preserves_direction
#print axioms SectorLisp.Intel8086.InterruptEntry.enter_stack_three_words
#print axioms SectorLisp.Intel8086.InterruptEntry.enter_register_frame
#print axioms SectorLisp.Intel8086.InterruptEntry.enter_segment_frame
#print axioms SectorLisp.Intel8086.InterruptEntry.iret_stack_three_words
#print axioms SectorLisp.Intel8086.InterruptEntry.iret_memory_frame
#print axioms SectorLisp.Intel8086.InterruptEntry.iret_restores_image
#print axioms SectorLisp.Intel8086.InterruptEntry.iret_register_frame
