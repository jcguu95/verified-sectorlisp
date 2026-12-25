import SectorLisp.X86.KeyboardInputPrivatePrefixKernelCheck
import SectorLisp.X86.KeyboardInputRamKernelCheck

namespace SectorLisp.X86.FirmwareKeyboardInputSavedRam
open FirmwareKeyboardProgramDraft FirmwareKeyboardFetchDraft FirmwareKeyboardPushPopDraft
open FirmwareKeyboardInputSegment FirmwareKeyboardInputReadPipeline FirmwareKeyboardSaveCursorDraft

/-- Boot-stack writes preserve every byte in the private/input regions. -/
theorem boot_byte {memory : Memory} (offset value : Word) {point : Address}
    (lower : 196608≤point.toNat) :
    (write16 memory (physical 0x7c0 offset) value) point=memory point := by
  have upper : (physical 0x7c0 offset).toNat+1<196608 := by
    rw [physical_boot_toNat];have bound:=offset.isLt;omega
  apply write16_frame
  · intro equal;have same:=congrArg BitVec.toNat equal;omega
  · intro equal
    have same:=congrArg BitVec.toNat equal
    have next : (physical 0x7c0 offset+1).toNat=(physical 0x7c0 offset).toNat+1 := by
      change ((physical 0x7c0 offset).toNat+1)%1048576=(physical 0x7c0 offset).toNat+1
      exact Nat.mod_eq_of_lt (by omega)
    rw [next] at same;omega

theorem boot_word {memory : Memory} (offset value : Word) {point : Address}
    (lower : 196608≤point.toNat) (upper : point.toNat+1<1048576) :
    read16 (write16 memory (physical 0x7c0 offset) value) point=read16 memory point := by
  have next : (point+1).toNat=point.toNat+1 := by
    change (point.toNat+1)%1048576=point.toNat+1
    exact Nat.mod_eq_of_lt upper
  unfold read16
  rw [boot_byte offset value lower,boot_byte offset value (by rw [next];omega)]

/-- The six-step input prefix preserves the real saved SI word in private
RAM; its stack writes have no overlap with the saved word. -/
theorem private_saved (before : State) (ss : before.segments .ss=0x7c0)
    (cs : before.segments .cs=keyboardSegment) :
    read16 (privateKey before).memory (physical keyboardSegment 258)=
      read16 before.memory (physical keyboardSegment 258) := by
  change read16 (write16 (write16 before.memory
    (physical (before.segments .ss) (before.regs .sp-2)) inputSegment)
    (physical (before.segments .ss) (((before.regs .sp-2)+2)-2))
    (before.segments .cs)) (physical keyboardSegment 258)=_
  rw [ss,cs,BitVec.sub_add_cancel]
  rw [boot_word _ _ (by decide) (by decide),boot_word _ _ (by decide) (by decide)]

/-- The input read is from the original input RAM, despite the actual
segment-load stack store. The read cursor remains the incoming SI. -/
theorem segment_input_read (before : State) (ss : before.segments .ss=0x7c0) :
    read16 (popSegment before).memory (physical inputSegment ((popSegment before).regs .si))=
      read16 before.memory (physical inputSegment (before.regs .si)) := by
  change read16 (write16 before.memory (physical (before.segments .ss) (before.regs .sp-2)) inputSegment)
    (physical inputSegment (before.regs .si))=_
  rw [ss]
  have bound:=(before.regs .si).isLt
  have location : (physical inputSegment (before.regs .si)).toNat=524288+(before.regs .si).toNat := by
    change (524288+(before.regs .si).toNat)%1048576=_
    exact Nat.mod_eq_of_lt (by omega)
  exact boot_word _ _ (by rw [location];omega) (by rw [location];omega)

/-- Private bookkeeping stores cannot change the input word at any16-bit cursor. -/
theorem input_private_word (memory : Memory) (offset value cursor : Word) :
    read16 (write16 memory (physical keyboardSegment offset) value) (physical inputSegment cursor)=
      read16 memory (physical inputSegment cursor) := by
  have bound:=cursor.isLt
  have location : (physical inputSegment cursor).toNat=524288+cursor.toNat := by
    change (524288+cursor.toNat)%1048576=_
    exact Nat.mod_eq_of_lt (by omega)
  have next : (physical inputSegment cursor+1).toNat=524288+cursor.toNat+1 := by
    change ((physical inputSegment cursor).toNat+1)%1048576=_
    rw [location];exact Nat.mod_eq_of_lt (by omega)
  unfold read16
  rw [FirmwareKeyboardInputRam.private_write _ _ (by rw [location];omega),
    FirmwareKeyboardInputRam.private_write _ _ (by rw [next];omega)]

/-- Boot temporary stores likewise leave every input word intact. -/
theorem input_boot_word (memory : Memory) (offset value cursor : Word) :
    read16 (write16 memory (physical 0x7c0 offset) value) (physical inputSegment cursor)=
      read16 memory (physical inputSegment cursor) := by
  have bound:=cursor.isLt
  have location : (physical inputSegment cursor).toNat=524288+cursor.toNat := by
    change (524288+cursor.toNat)%1048576=_
    exact Nat.mod_eq_of_lt (by omega)
  exact boot_word _ _ (by rw [location];omega) (by rw [location];omega)

/-- The cursor/key commits preserve the separate saved-SI word. -/
theorem commit_saved (before : State) (ds : before.segments .ds=keyboardSegment) :
    read16 (FirmwareKeyboardCommitKey.saveKey before).memory (physical keyboardSegment 258)=
      read16 before.memory (physical keyboardSegment 258) := by
  rw [FirmwareKeyboardCommitKey.saved_memory before ds]
  rw [read16_frame (by decide) (by decide) (by decide) (by decide)]
  exact read16_frame (by decide) (by decide) (by decide) (by decide)

/-- SI in the input-segment-loading prefix is the original SI, even though
its stack write and DS value are taken from actual RAM. -/
theorem segment_si (before : State) : (popSegment before).regs .si=before.regs .si := by
  rfl

end SectorLisp.X86.FirmwareKeyboardInputSavedRam
#print axioms SectorLisp.X86.FirmwareKeyboardInputSavedRam.private_saved
#print axioms SectorLisp.X86.FirmwareKeyboardInputSavedRam.segment_si
