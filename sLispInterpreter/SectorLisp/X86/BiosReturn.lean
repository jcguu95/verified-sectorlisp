import SectorLisp.X86.InterruptFrame

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

/-- Preserve the two physical bytes of one saved stack word. This is a
firmware/environment obligation, not an assumed interpreter result. -/
def SavedWordBytes (entered exited : State) (distance : Nat) : Prop :=
  let address := physical (entered.segments .ss)
    (entered.regs .sp+BitVec.ofNat 16 distance)
  exited.memory address = entered.memory address ∧
    exited.memory (address+1) = entered.memory (address+1)

/-- The BIOS body may edit its saved flag image and may clobber general
registers. Its actual return-stack position and saved IP/CS bytes must survive.
This contract does not require the handler CS to equal the boot segment. -/
structure BiosReturnFrame (entered exited : State) : Prop where
  stack : exited.regs .sp = entered.regs .sp
  ss : exited.segments .ss = entered.segments .ss
  savedIp : SavedWordBytes entered exited 0
  savedCs : SavedWordBytes entered exited 2

theorem saved_word_read {entered exited : State} {distance : Nat}
    (stack : exited.regs .sp = entered.regs .sp)
    (ss : exited.segments .ss = entered.segments .ss)
    (bytes : SavedWordBytes entered exited distance) :
    loadWord exited .ss (exited.regs .sp+BitVec.ofNat 16 distance) =
      loadWord entered .ss (entered.regs .sp+BitVec.ofNat 16 distance) := by
  unfold loadWord
  rw [stack,ss]
  unfold read16
  rw [bytes.1,bytes.2]

/-- Correct return follows from real INT stores, byte preservation by the
BIOS body, and real IRET reads. Flags are decoded from the BIOS's actual saved
image; neither the return IP nor a Lisp value is a BIOS postcondition. -/
theorem bios_iret_return {st exited : State} (layout : InterruptLayout st)
    (vector : Byte) (length : Nat) (image : Word)
    (frame : BiosReturnFrame (interruptData st vector length image) exited) :
    let out := iretData exited
    out.ip = st.ip+BitVec.ofNat 16 length ∧
    out.segments .cs = st.segments .cs ∧ out.regs .sp = st.regs .sp ∧
    out.flags = flagsOfWord (loadWord exited .ss (exited.regs .sp+BitVec.ofNat 16 4)) ∧
    (∀ reg, reg ≠ .sp → out.regs reg = exited.regs reg) ∧
    (∀ segment, segment ≠ .cs → out.segments segment = exited.segments segment) ∧
    out.memory = exited.memory := by
  have saved := interrupt_saved_words layout vector length image
  have offsets := interrupt_stack_offsets layout vector length image
  have ipWord := saved_word_read frame.stack frame.ss frame.savedIp
  have csWord := saved_word_read frame.stack frame.ss frame.savedCs
  have ipRead : loadWord exited .ss (exited.regs .sp) =
      st.ip+BitVec.ofNat 16 length := by
    simpa using ipWord.trans (by simpa using saved.1)
  have csRead := csWord.trans saved.2.1
  have returned := iretData_return_words exited
  refine ⟨returned.1.trans ipRead,returned.2.1.trans csRead,?_,
    returned.2.2.1,?_,?_,iretData_memory exited⟩
  · rw [returned.2.2.2,frame.stack]
    exact offsets.2.2
  · intro reg apart
    change (if reg=.sp then _ else exited.regs reg) = _
    exact if_neg apart
  · intro segment apart
    change (if segment=.cs then _ else exited.segments segment) = _
    exact if_neg apart

/-- A service that also preserves the saved FLAGS bytes restores all nine
modeled flags. This is an additional ABI obligation, not inferred from the
reference manual's statement that the service returns no data. -/
theorem bios_iret_flags_preserved {st exited : State} (layout : InterruptLayout st)
    (vector : Byte) (length : Nat) {image : Word}
    (validImage : FlagsImage st.flags image)
    (frame : BiosReturnFrame (interruptData st vector length image) exited)
    (flagsBytes : SavedWordBytes (interruptData st vector length image) exited 4) :
    (iretData exited).flags = st.flags := by
  have saved := interrupt_saved_words layout vector length image
  have flagsRead := saved_word_read frame.stack frame.ss flagsBytes
  rw [(iretData_return_words exited).2.2.1,flagsRead,saved.2.2]
  exact validImage

/-- IRET adds no memory writes. Any byte frame established for the BIOS body
therefore survives its actual return, including the original interpreter code
bytes even while the BIOS handler itself executes in another CS. -/
theorem bios_iret_memory_frame {before exited : State} (protectedBytes : Address → Prop)
    (frame : ∀ address, protectedBytes address → exited.memory address = before.memory address) :
    ∀ address, protectedBytes address → (iretData exited).memory address = before.memory address := by
  intro address inside
  exact frame address inside

end SectorLisp.X86

#print axioms SectorLisp.X86.saved_word_read
#print axioms SectorLisp.X86.bios_iret_return
#print axioms SectorLisp.X86.bios_iret_flags_preserved
#print axioms SectorLisp.X86.bios_iret_memory_frame
