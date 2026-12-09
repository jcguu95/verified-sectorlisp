import SectorLisp.X86.EvlisPrelude
import SectorLisp.X86.ContextualCpuFrameKernelCheck

namespace SectorLisp.X86.FirmwareAdmittedEvlisPrepFrameDraft

open ContextualFirmwareDesignDraft FirmwareCpuWriteFrameDraft

/- SOURCE_ONLY / UNCOMPILED. PUSH227 reads the actual DS:[BX+DI] operand;
   MOV229 is readonly; CALL231 writes the actual next IP in the second slot.
   The original lower516/upper/SSboot suffice, without a callee result or frame. -/
theorem evlis_prep_push_outside {before : State} (ss : before.segments .ss=0x7c0)
    (lower : 516≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768) :
    OutsideInterpreterWriteFrame before (evlisPrep1 before) := by
  have offset : (before.regs .sp-2).toNat=(before.regs .sp).toNat-2 :=
    word_decrement_toNat (before.regs .sp) 2 (by omega)
  intro point outside
  change write16 before.memory (physical (before.segments .ss) (before.regs .sp-2))
    (readOperand before (.memory ⟨some .bx,some .di,0,.ds⟩)) point=before.memory point
  rw [ss]
  exact boot_word_frame before.memory (before.regs .sp-2)
    (readOperand before (.memory ⟨some .bx,some .di,0,.ds⟩))
    (by rw [offset]; omega) point outside

theorem evlis_prep_mov_outside (before : State) :
    OutsideInterpreterWriteFrame (evlisPrep1 before) (evlisPrep2 before) := by
  intro point outside
  rfl

theorem evlis_prep_call_outside {before : State} (ss : before.segments .ss=0x7c0)
    (lower : 516≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768) :
    OutsideInterpreterWriteFrame (evlisPrep2 before) (evlisPrep3 before) := by
  have firstNat : (before.regs .sp-2).toNat=(before.regs .sp).toNat-2 :=
    word_decrement_toNat (before.regs .sp) 2 (by omega)
  have secondSp : (evlisPrep2 before).regs .sp=before.regs .sp-2 := rfl
  have secondNat : ((evlisPrep2 before).regs .sp-2).toNat=(before.regs .sp).toNat-4 := by
    rw [secondSp]
    have second : (before.regs .sp-2-2).toNat=(before.regs .sp-2).toNat-2 :=
      word_decrement_toNat (before.regs .sp-2) 2 (by rw [firstNat]; omega)
    rw [second,firstNat]
    omega
  have secondSs : (evlisPrep2 before).segments .ss=0x7c0 := ss
  intro point outside
  change write16 (evlisPrep2 before).memory
    (physical ((evlisPrep2 before).segments .ss) ((evlisPrep2 before).regs .sp-2))
    ((evlisPrep2 before).ip+3) point=(evlisPrep2 before).memory point
  rw [secondSs]
  exact boot_word_frame (evlisPrep2 before).memory ((evlisPrep2 before).regs .sp-2)
    ((evlisPrep2 before).ip+3) (by rw [secondNat]; omega) point outside

theorem evlis_prep_three_adjacent_frames {before : State}
    (entry : before.ip=227) (ss : before.segments .ss=0x7c0)
    (lower : 516≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768) :
    OutsideInterpreterWriteFrame before (evlisPrep1 before) ∧
    OutsideInterpreterWriteFrame (evlisPrep1 before) (evlisPrep2 before) ∧
    OutsideInterpreterWriteFrame (evlisPrep2 before) (evlisPrep3 before) ∧
    (evlisPrep3 before).regs .sp=before.regs .sp-2-2 ∧
    loadWord (evlisPrep3 before) .ss ((evlisPrep3 before).regs .sp)=234 := by
  exact ⟨evlis_prep_push_outside ss lower upper,evlis_prep_mov_outside before,
    evlis_prep_call_outside ss lower upper,(evlis_prep_frame before).1,evlis_prep_return entry⟩

end SectorLisp.X86.FirmwareAdmittedEvlisPrepFrameDraft

#print axioms SectorLisp.X86.FirmwareAdmittedEvlisPrepFrameDraft.evlis_prep_push_outside
#print axioms SectorLisp.X86.FirmwareAdmittedEvlisPrepFrameDraft.evlis_prep_mov_outside
#print axioms SectorLisp.X86.FirmwareAdmittedEvlisPrepFrameDraft.evlis_prep_call_outside
#print axioms SectorLisp.X86.FirmwareAdmittedEvlisPrepFrameDraft.evlis_prep_three_adjacent_frames
