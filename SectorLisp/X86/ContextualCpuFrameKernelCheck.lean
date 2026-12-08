import SectorLisp.X86.ContextualFirmwareKernelCheck

namespace SectorLisp.X86.FirmwareCpuWriteFrameDraft

open ContextualFirmwareDesignDraft

/- UNCOMPILED local producers for actual data actions. The explicit ES/segment
and word-offset hypotheses are retained. No theorem asserts a frame for all
CPU instructions, intervening interrupts, or a physical firmware environment. -/

theorem boot_byte_frame (memory : Memory) (offset : Word) (value : Byte)
    (point : Address) (outside : point.toNat<31744 ∨ 97280≤point.toNat) :
    storeByte memory (physical 0x7c0 offset) value point=memory point := by
  have position := physical_boot_toNat offset
  have bound : offset.toNat<65536 := offset.isLt
  have apart : point≠physical 0x7c0 offset := by
    intro same
    have number := congrArg BitVec.toNat same
    rw [position] at number
    rcases outside with low | high <;> omega
  exact if_neg apart

/-- One actual byte write, at any modular 16-bit offset in the fixed segment. -/
theorem store_byte_outside (before : State) (segment : Segment)
    (boot : before.segments segment=0x7c0) (offset : Word) (value : Byte) :
    OutsideInterpreterWriteFrame before
      (setMemory before (storeByte before.memory
        (physical (before.segments segment) offset) value)) := by
  intro point outside
  change storeByte before.memory (physical (before.segments segment) offset)
    value point=before.memory point
  rw [boot]
  exact boot_byte_frame before.memory offset value point outside

theorem movsb_data_outside (before : State) (es : before.segments .es=0x7c0) :
    OutsideInterpreterWriteFrame before (movsbData before) := by
  intro point outside
  change storeByte before.memory (physical (before.segments .es) (before.regs .di))
    (before.memory (physical (before.segments .ds) (before.regs .si))) point=
      before.memory point
  rw [es]
  exact boot_byte_frame _ _ _ point outside

theorem stosb_data_outside (before : State) (es : before.segments .es=0x7c0) :
    OutsideInterpreterWriteFrame before (stosbData before) := by
  intro point outside
  change storeByte before.memory (physical (before.segments .es) (before.regs .di))
    (readByteReg before .al) point=before.memory point
  rw [es]
  exact boot_byte_frame _ _ _ point outside

/-- Every iteration uses the actual current DI and memory. No DF or offset
nonwrapping assumption is needed for this byte-write footprint. -/
theorem rep_movsb_loop_outside (count : Nat) (before : State)
    (es : before.segments .es=0x7c0) :
    OutsideInterpreterWriteFrame before (repMovsbLoop count before) := by
  induction count generalizing before with
  | zero =>
    intro point outside
    rfl
  | succ count ih =>
    let next := setReg (movsbData before) .cx (before.regs .cx-1)
    have nextEs : next.segments .es=0x7c0 := es
    have rest := ih next nextEs
    have first := movsb_data_outside before es
    intro point outside
    change (repMovsbLoop count next).memory point=before.memory point
    exact (rest point outside).trans (first point outside)

theorem rep_movsb_loop_outside_and_segments (count : Nat) (before : State)
    (es : before.segments .es=0x7c0) :
    OutsideInterpreterWriteFrame before (repMovsbLoop count before) ∧
      (repMovsbLoop count before).segments=before.segments := by
  exact ⟨rep_movsb_loop_outside count before es,repMovsbLoop_segments count before⟩

theorem rep_movsb_data_outside (before : State) (es : before.segments .es=0x7c0) :
    OutsideInterpreterWriteFrame before (repMovsbData before) :=
  rep_movsb_loop_outside (before.regs .cx).toNat before es

/-- The actual decoded REP action advances IP before executing its data loop. -/
theorem rep_movsb_execute_outside (before : State) (length : Nat)
    (es : before.segments .es=0x7c0) :
    OutsideInterpreterWriteFrame before (execute .repMovsb length before) := by
  have frame := rep_movsb_data_outside
    (setIp before (before.ip+BitVec.ofNat 16 length)) es
  exact frame

theorem stosb_execute_outside (before : State) (length : Nat)
    (es : before.segments .es=0x7c0) :
    OutsideInterpreterWriteFrame before (FullCore.execute .stosb length before) := by
  exact stosb_data_outside before es

/-- A word store needs its second byte to remain inside the boot segment. -/
theorem boot_word_frame (memory : Memory) (offset value : Word)
    (noWrap : offset.toNat+1<65536) (point : Address)
    (outside : point.toNat<31744 ∨ 97280≤point.toNat) :
    write16 memory (physical 0x7c0 offset) value point=memory point := by
  have position := physical_boot_toNat offset
  apply write16_interval_frame (lower := 31744) (upper := 97280)
  · rw [position]
    omega
  · rw [position]
    omega
  · rw [position]
    omega
  · exact outside

theorem store_word_outside (before : State) (segment : Segment)
    (boot : before.segments segment=0x7c0) (offset value : Word)
    (noWrap : offset.toNat+1<65536) :
    OutsideInterpreterWriteFrame before (storeWord before segment offset value) := by
  intro point outside
  change write16 before.memory (physical (before.segments segment) offset)
    value point=before.memory point
  rw [boot]
  exact boot_word_frame before.memory offset value noWrap point outside

end SectorLisp.X86.FirmwareCpuWriteFrameDraft

#print axioms SectorLisp.X86.FirmwareCpuWriteFrameDraft.boot_byte_frame
#print axioms SectorLisp.X86.FirmwareCpuWriteFrameDraft.store_byte_outside
#print axioms SectorLisp.X86.FirmwareCpuWriteFrameDraft.movsb_data_outside
#print axioms SectorLisp.X86.FirmwareCpuWriteFrameDraft.stosb_data_outside
#print axioms SectorLisp.X86.FirmwareCpuWriteFrameDraft.rep_movsb_loop_outside
#print axioms SectorLisp.X86.FirmwareCpuWriteFrameDraft.rep_movsb_loop_outside_and_segments
#print axioms SectorLisp.X86.FirmwareCpuWriteFrameDraft.rep_movsb_data_outside
#print axioms SectorLisp.X86.FirmwareCpuWriteFrameDraft.rep_movsb_execute_outside
#print axioms SectorLisp.X86.FirmwareCpuWriteFrameDraft.stosb_execute_outside
#print axioms SectorLisp.X86.FirmwareCpuWriteFrameDraft.boot_word_frame
#print axioms SectorLisp.X86.FirmwareCpuWriteFrameDraft.store_word_outside
