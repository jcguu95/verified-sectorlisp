import SectorLisp.X86.KeyboardInputSavedRamKernelCheck

namespace SectorLisp.X86.FirmwareKeyboardInterruptInputRam
open FirmwareKeyboardProgramDraft FirmwareKeyboardInputSavedRam

/-- The three real INT stores cannot change the private cursor word. -/
theorem interrupt_cursor {before : State} (ss : before.segments .ss=0x7c0) (image : Word) :
    read16 (interruptData before (BitVec.ofNat 8 22) 2 image).memory (physical keyboardSegment 256)=
      read16 before.memory (physical keyboardSegment 256) := by
  rw [interruptData_memory,ss]
  rw [boot_word _ _ (by decide) (by decide),boot_word _ _ (by decide) (by decide),
    boot_word _ _ (by decide) (by decide)]

/-- The three real INT stores leave every original input word intact. -/
theorem interrupt_input {before : State} (ss : before.segments .ss=0x7c0) (image cursor : Word) :
    read16 (interruptData before (BitVec.ofNat 8 22) 2 image).memory (physical inputSegment cursor)=
      read16 before.memory (physical inputSegment cursor) := by
  rw [interruptData_memory,ss]
  rw [input_boot_word,input_boot_word,input_boot_word]

end SectorLisp.X86.FirmwareKeyboardInterruptInputRam
#print axioms SectorLisp.X86.FirmwareKeyboardInterruptInputRam.interrupt_cursor
#print axioms SectorLisp.X86.FirmwareKeyboardInterruptInputRam.interrupt_input
