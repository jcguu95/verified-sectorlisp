import SectorLisp.X86.KeyboardContextTransportKernelCheck

-- Append-only proof body; requires the UNCOMPILED vector/fetch joint candidate.
namespace SectorLisp.X86.FirmwareKeyboardInterruptEntryDraft

open FirmwareKeyboardProgramDraft FirmwareKeyboardFetchDraft FirmwareKeyboardVectorDraft

/-- The loaded 48-byte handler lies beyond the interpreter and INT stack. -/
theorem handler_address_toNat (offset : Nat) (bound : offset < programBytes.length) :
    (physical keyboardSegment (BitVec.ofNat 16 offset)).toNat = 196608 + offset := by
  rw [program_length] at bound
  change (196608 + offset % 65536) % 1048576 = 196608 + offset
  rw [Nat.mod_eq_of_lt (by omega : offset < 65536)]
  exact Nat.mod_eq_of_lt (by omega)

/-- Actual INT stack stores preserve each loaded handler byte. -/
theorem interrupt_handler_loaded {before : State} (layout : InterruptLayout before)
    (loaded : HandlerCodeLoaded before.memory) (vector : Byte) (length : Nat) (image : Word) :
    HandlerCodeLoaded (interruptData before vector length image).memory := by
  intro offset bound
  have point := handler_address_toNat offset bound
  have upper := layout.upper
  have frame := interrupt_byte_frame layout vector length image
    (p := physical keyboardSegment (BitVec.ofNat 16 offset))
    (Or.inr (by rw [point]; omega))
  rw [frame]
  exact loaded offset bound

/-- The actual IVT reads and stack writes produce the loaded first decode.
No handler endpoint, queue answer, ABI or Lisp completion is assumed. -/
theorem keyboard_interrupt_loaded_first_decode {before : State}
    (layout : InterruptLayout before) (vector : KeyboardVectorCompatible before.memory)
    (loaded : HandlerCodeLoaded before.memory) (image : Word) :
    HandlerCodeLoaded (interruptData before (BitVec.ofNat 8 22) 2 image).memory ∧
    (interruptData before (BitVec.ofNat 8 22) 2 image).segments .cs = keyboardSegment ∧
    (interruptData before (BitVec.ofNat 8 22) 2 image).ip = BitVec.ofNat 16 0 ∧
    ArchitectureCore.decode (fetch (interruptData before (BitVec.ofNat 8 22) 2 image)) =
      some (.base (.base (.incWord .sp)), 1) := by
  have memory := interrupt_handler_loaded layout loaded (BitVec.ofNat 8 22) 2 image
  have target := keyboard_interrupt_program_target layout vector image
  exact ⟨memory, target.1, target.2, handler_first_decode memory target.1 target.2⟩

end SectorLisp.X86.FirmwareKeyboardInterruptEntryDraft

#print axioms SectorLisp.X86.FirmwareKeyboardInterruptEntryDraft.handler_address_toNat
#print axioms SectorLisp.X86.FirmwareKeyboardInterruptEntryDraft.interrupt_handler_loaded
#print axioms SectorLisp.X86.FirmwareKeyboardInterruptEntryDraft.keyboard_interrupt_loaded_first_decode


namespace SectorLisp.X86.FirmwareKeyboardFirstStepDraft

open FirmwareKeyboardProgramDraft FirmwareKeyboardFetchDraft

/- UNCOMPILED appendix to the exact uncompiled generic-fetch source above.
Only initial loaded memory and actual handler CS/IP facts are premises.
The endpoint is the actual Runtime action, never an assumed successful run. -/

def firstIncState (auxiliary : Bool) (entered : State) : State :=
  RuntimeCore.execute auxiliary (.base (.incWord .sp)) 1 entered

theorem first_inc_frame (auxiliary : Bool) (entered : State) :
    (firstIncState auxiliary entered).memory=entered.memory ∧
    (firstIncState auxiliary entered).segments=entered.segments ∧
    (firstIncState auxiliary entered).regs .sp=entered.regs .sp+1 ∧
    (firstIncState auxiliary entered).ip=entered.ip+BitVec.ofNat 16 1 ∧
    (firstIncState auxiliary entered).flags.direction=entered.flags.direction := by
  exact ⟨rfl,rfl,rfl,rfl,(incWordData_control entered .sp).2.1⟩

/-- Exactly one decoded INC SP, with its actual architecture transition and
full local frame. No queue, firmware return, natural-SP bound or BIOS result
is supplied as a premise. The undefined AF choice remains arbitrary. -/
theorem handler_first_inc_actual {entered : State}
    (loaded : HandlerCodeLoaded entered.memory)
    (cs : entered.segments .cs=keyboardSegment)
    (entry : entered.ip=BitVec.ofNat 16 0) (auxiliary : Bool) :
    RuntimeCore.Step entered (firstIncState auxiliary entered) ∧
    ArchitectureCore.Step entered (firstIncState auxiliary entered) ∧
    (firstIncState auxiliary entered).ip=BitVec.ofNat 16 1 ∧
    (firstIncState auxiliary entered).regs .sp=entered.regs .sp+1 ∧
    (firstIncState auxiliary entered).memory=entered.memory ∧
    (firstIncState auxiliary entered).segments=entered.segments ∧
    (firstIncState auxiliary entered).flags.direction=entered.flags.direction ∧
    HandlerCodeLoaded (firstIncState auxiliary entered).memory := by
  have consumed := handler_site_fetch_prefix loaded cs .inc_sp_0 entry
  change (fetch entered).take 1=[0x44] at consumed
  have decodedPrefix : ∀ suffix : List Nat,
      RuntimeCore.decode ([0x44]++suffix)=some (.base (.incWord .sp),1) := by
    intro suffix
    cases suffix <;> rfl
  have decoded := decodedPrefix ((fetch entered).drop 1)
  rw [← consumed,List.take_append_drop] at decoded
  have runtime : RuntimeCore.Step entered (firstIncState auxiliary entered) := by
    refine ⟨auxiliary,?_⟩
    simp only [RuntimeCore.stepWithAuxiliary,decoded,firstIncState] <;> rfl
  have frame := first_inc_frame auxiliary entered
  have ip : (firstIncState auxiliary entered).ip=BitVec.ofNat 16 1 := by
    rw [frame.2.2.2.1,entry] <;> rfl
  have nextCode : HandlerCodeLoaded (firstIncState auxiliary entered).memory := by
    rw [frame.1]
    exact loaded
  exact ⟨runtime,ArchitectureCore.base_step_lift runtime,ip,frame.2.2.1,
    frame.1,frame.2.1,frame.2.2.2.2,nextCode⟩

/-- The first action's unchanged loaded memory and CS justify the next site
fetch; this is a decoder statement, not a completed second step. -/
theorem handler_second_inc_decode {entered : State}
    (loaded : HandlerCodeLoaded entered.memory)
    (cs : entered.segments .cs=keyboardSegment)
    (entry : entered.ip=BitVec.ofNat 16 0) (auxiliary : Bool) :
    ArchitectureCore.decode (fetch (firstIncState auxiliary entered))=
      some (.base (.base (.incWord .sp)),1) := by
  have first := handler_first_inc_actual loaded cs entry auxiliary
  have frame := first_inc_frame auxiliary entered
  have nextCs : (firstIncState auxiliary entered).segments .cs=keyboardSegment :=
    (congrFun frame.2.1 .cs).trans cs
  have nextCode := first.2.2.2.2.2.2.2
  exact handler_site_decode nextCode nextCs .inc_sp_1 first.2.2.1

end SectorLisp.X86.FirmwareKeyboardFirstStepDraft

#print axioms SectorLisp.X86.FirmwareKeyboardFirstStepDraft.first_inc_frame
#print axioms SectorLisp.X86.FirmwareKeyboardFirstStepDraft.handler_first_inc_actual
#print axioms SectorLisp.X86.FirmwareKeyboardFirstStepDraft.handler_second_inc_decode


namespace SectorLisp.X86.FirmwareKeyboardCodeWriteDraft

open FirmwareKeyboardProgramDraft
open FirmwareKeyboardFetchDraft

-- The complete private segment fits below the 20-bit physical bus boundary.
theorem handler_segment_address_nat (offset : Word) :
    (physical keyboardSegment offset).toNat = 196608 + offset.toNat := by
  have segmentNat : keyboardSegment.toNat = 12288 := by decide
  have offsetBound : offset.toNat < 65536 := offset.isLt
  have sumBound : 16*keyboardSegment.toNat + offset.toNat < 1048576 := by
    rw [segmentNat]
    omega
  calc
    (physical keyboardSegment offset).toNat =
        (16*keyboardSegment.toNat + offset.toNat) % 1048576 := by rfl
    _ = 16*keyboardSegment.toNat + offset.toNat := Nat.mod_eq_of_lt sumBound
    _ = 196608 + offset.toNat := by rw [segmentNat]

private theorem handler_code_point_nat (index : Nat) (inside : index < 48) :
    (physical keyboardSegment (BitVec.ofNat 16 index)).toNat = 196608 + index := by
  rw [handler_segment_address_nat]
  have indexNat : (BitVec.ofNat 16 index).toNat = index := by
    change index % 65536 = index
    exact Nat.mod_eq_of_lt (by omega)
  rw [indexNat]

-- Numeric separation is about the actual write address, not a supplied output frame.
theorem handler_loaded_write16_away {memory : Memory} (loaded : HandlerCodeLoaded memory)
    (address : Address) (value : Word) (bus : address.toNat + 1 < 1048576)
    (away : address.toNat + 2 ≤ 196608 ∨ 196656 ≤ address.toNat) :
    HandlerCodeLoaded (write16 memory address value) := by
  intro index inside
  have indexBound : index < 48 := by simpa only [program_length] using inside
  let point := physical keyboardSegment (BitVec.ofNat 16 index)
  have position : point.toNat = 196608 + index := handler_code_point_nat index indexBound
  have apart : point ≠ address ∧ point ≠ address + 1 := by
    apply word_interval_apart (lower := address.toNat) (upper := address.toNat+2)
      bus (Nat.le_refl _) (Nat.le_refl _)
    rcases away with low | high
    · exact Or.inr (by rw [position]; omega)
    · exact Or.inl (by rw [position]; omega)
  change ((write16 memory address value) point).toNat = handlerByte index
  rw [write16_frame apart.1 apart.2]
  exact loaded index inside

-- A bounded boot word write is far below the handler image.
theorem handler_loaded_boot_write16 {memory : Memory} (loaded : HandlerCodeLoaded memory)
    (offset value : Word) (noWrap : offset.toNat+1 < 65536) :
    HandlerCodeLoaded (write16 memory (physical 0x7c0 offset) value) := by
  have position := physical_boot_toNat offset
  apply handler_loaded_write16_away loaded
  · rw [position]
    omega
  · exact Or.inl (by rw [position]; omega)

-- Code preservation alone permits any private word at or after offset 48.
theorem handler_loaded_private_write16 {memory : Memory} (loaded : HandlerCodeLoaded memory)
    (offset value : Word) (aboveCode : 48 ≤ offset.toNat) :
    HandlerCodeLoaded (write16 memory (physical keyboardSegment offset) value) := by
  have position := handler_segment_address_nat offset
  have offsetBound : offset.toNat < 65536 := offset.isLt
  apply handler_loaded_write16_away loaded
  · rw [position]
    omega
  · exact Or.inr (by rw [position]; omega)

theorem handler_loaded_boot_store {before : State} (loaded : HandlerCodeLoaded before.memory)
    (segment : Segment) (boot : before.segments segment = 0x7c0)
    (offset value : Word) (noWrap : offset.toNat+1 < 65536) :
    HandlerCodeLoaded (storeWord before segment offset value).memory := by
  change HandlerCodeLoaded
    (write16 before.memory (physical (before.segments segment) offset) value)
  rw [boot]
  exact handler_loaded_boot_write16 loaded offset value noWrap

theorem handler_loaded_private_store {before : State} (loaded : HandlerCodeLoaded before.memory)
    (ds : before.segments .ds = keyboardSegment) (offset value : Word)
    (aboveCode : 48 ≤ offset.toNat) :
    HandlerCodeLoaded (storeWord before .ds offset value).memory := by
  change HandlerCodeLoaded
    (write16 before.memory (physical (before.segments .ds) offset) value)
  rw [ds]
  exact handler_loaded_private_write16 loaded offset value aboveCode

theorem handler_loaded_cursor_store {before : State} (loaded : HandlerCodeLoaded before.memory)
    (ds : before.segments .ds = keyboardSegment) (value : Word) :
    HandlerCodeLoaded (storeWord before .ds (BitVec.ofNat 16 256) value).memory :=
  handler_loaded_private_store loaded ds (BitVec.ofNat 16 256) value (by decide)

theorem handler_loaded_si_store {before : State} (loaded : HandlerCodeLoaded before.memory)
    (ds : before.segments .ds = keyboardSegment) (value : Word) :
    HandlerCodeLoaded (storeWord before .ds (BitVec.ofNat 16 258) value).memory :=
  handler_loaded_private_store loaded ds (BitVec.ofNat 16 258) value (by decide)

theorem handler_loaded_key_store {before : State} (loaded : HandlerCodeLoaded before.memory)
    (ds : before.segments .ds = keyboardSegment) (value : Word) :
    HandlerCodeLoaded (storeWord before .ds (BitVec.ofNat 16 260) value).memory :=
  handler_loaded_private_store loaded ds (BitVec.ofNat 16 260) value (by decide)

end SectorLisp.X86.FirmwareKeyboardCodeWriteDraft

#print axioms SectorLisp.X86.FirmwareKeyboardCodeWriteDraft.handler_segment_address_nat
#print axioms SectorLisp.X86.FirmwareKeyboardCodeWriteDraft.handler_loaded_write16_away
#print axioms SectorLisp.X86.FirmwareKeyboardCodeWriteDraft.handler_loaded_boot_write16
#print axioms SectorLisp.X86.FirmwareKeyboardCodeWriteDraft.handler_loaded_private_write16
#print axioms SectorLisp.X86.FirmwareKeyboardCodeWriteDraft.handler_loaded_boot_store
#print axioms SectorLisp.X86.FirmwareKeyboardCodeWriteDraft.handler_loaded_private_store
#print axioms SectorLisp.X86.FirmwareKeyboardCodeWriteDraft.handler_loaded_cursor_store
#print axioms SectorLisp.X86.FirmwareKeyboardCodeWriteDraft.handler_loaded_si_store
#print axioms SectorLisp.X86.FirmwareKeyboardCodeWriteDraft.handler_loaded_key_store
