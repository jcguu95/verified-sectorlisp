import SectorLisp.X86.EvlisTailPrelude
import SectorLisp.X86.ContextualCpuFrameKernelCheck

namespace SectorLisp.X86.FirmwareAdmittedEvlisTailFrameDraft

open ContextualFirmwareDesignDraft FirmwareCpuWriteFrameDraft

/- SOURCE_ONLY / UNCOMPILED. POP234 reads the saved tail before either store.
   PUSH235 writes actual post-POP AX at the reused slot; CALL236 uses actual
   post-PUSH memory. Original lower514/upper/SSboot suffice for both stores. -/
private theorem tail_word_cancel (word : Word) : word+2-2=word := by
  apply BitVec.eq_of_toNat_eq
  have bound := word.isLt
  have two : (2 : Word).toNat=2 := by decide
  simp only [BitVec.toNat_add,BitVec.toNat_sub,two]
  omega

theorem evlis_tail_pop_outside (before : State) :
    OutsideInterpreterWriteFrame before (evlisTailPrep1 before) := by
  intro point outside
  rfl

theorem evlis_tail_push_outside {before : State} (ss : before.segments .ss=0x7c0)
    (lower : 514≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+3<32768) :
    OutsideInterpreterWriteFrame (evlisTailPrep1 before) (evlisTailPrep2 before) := by
  have slot : (evlisTailPrep1 before).regs .sp-2=before.regs .sp := by
    change before.regs .sp+2-2=before.regs .sp
    exact tail_word_cancel _
  have firstSs : (evlisTailPrep1 before).segments .ss=0x7c0 := ss
  intro point outside
  change write16 (evlisTailPrep1 before).memory
    (physical ((evlisTailPrep1 before).segments .ss) ((evlisTailPrep1 before).regs .sp-2))
    ((evlisTailPrep1 before).regs .ax) point=(evlisTailPrep1 before).memory point
  rw [firstSs,slot]
  exact boot_word_frame (evlisTailPrep1 before).memory (before.regs .sp)
    ((evlisTailPrep1 before).regs .ax) (by omega) point outside

theorem evlis_tail_call_outside {before : State} (ss : before.segments .ss=0x7c0)
    (lower : 514≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+3<32768) :
    OutsideInterpreterWriteFrame (evlisTailPrep2 before) (evlisTailPrep3 before) := by
  have secondSp : (evlisTailPrep2 before).regs .sp=before.regs .sp := by
    change before.regs .sp+2-2=before.regs .sp
    exact tail_word_cancel _
  have offset : (before.regs .sp-2).toNat=(before.regs .sp).toNat-2 :=
    word_decrement_toNat (before.regs .sp) 2 (by omega)
  have secondSs : (evlisTailPrep2 before).segments .ss=0x7c0 := ss
  intro point outside
  change write16 (evlisTailPrep2 before).memory
    (physical ((evlisTailPrep2 before).segments .ss) ((evlisTailPrep2 before).regs .sp-2))
    ((evlisTailPrep2 before).ip+3) point=(evlisTailPrep2 before).memory point
  rw [secondSs,secondSp]
  exact boot_word_frame (evlisTailPrep2 before).memory (before.regs .sp-2)
    ((evlisTailPrep2 before).ip+3) (by rw [offset]; omega) point outside

theorem evlis_tail_three_adjacent_frames {before : State}
    (entry : before.ip=234) (ss : before.segments .ss=0x7c0)
    (lower : 514≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+3<32768) :
    OutsideInterpreterWriteFrame before (evlisTailPrep1 before) ∧
    OutsideInterpreterWriteFrame (evlisTailPrep1 before) (evlisTailPrep2 before) ∧
    OutsideInterpreterWriteFrame (evlisTailPrep2 before) (evlisTailPrep3 before) ∧
    (evlisTailPrep1 before).regs .sp=before.regs .sp+2 ∧
    (evlisTailPrep2 before).regs .sp=before.regs .sp ∧
    (evlisTailPrep3 before).regs .sp=before.regs .sp-2 ∧
    loadWord (evlisTailPrep3 before) .ss ((evlisTailPrep3 before).regs .sp)=239 := by
  have secondSp : (evlisTailPrep2 before).regs .sp=before.regs .sp := by
    change before.regs .sp+2-2=before.regs .sp
    exact tail_word_cancel _
  exact ⟨evlis_tail_pop_outside before,evlis_tail_push_outside ss lower upper,
    evlis_tail_call_outside ss lower upper,rfl,secondSp,
    (evlis_tail_prep_frame before).1,evlis_tail_prep_return entry⟩

end SectorLisp.X86.FirmwareAdmittedEvlisTailFrameDraft

#print axioms SectorLisp.X86.FirmwareAdmittedEvlisTailFrameDraft.evlis_tail_pop_outside
#print axioms SectorLisp.X86.FirmwareAdmittedEvlisTailFrameDraft.evlis_tail_push_outside
#print axioms SectorLisp.X86.FirmwareAdmittedEvlisTailFrameDraft.evlis_tail_call_outside
#print axioms SectorLisp.X86.FirmwareAdmittedEvlisTailFrameDraft.evlis_tail_three_adjacent_frames
