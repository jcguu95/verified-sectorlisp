import SectorLisp.X86.KeyboardSiteMemoryKernelCheck

namespace SectorLisp.X86.FirmwareKeyboardProtectedMemory
open FirmwareKeyboardProgramDraft FirmwareKeyboardFetchDraft

/-- Addresses outside the boot stack and the three private scratch words.
The protected region includes both firmware images, IVT and input RAM.
The boot exclusion includes the extra byte of a word store at offset 65535. -/
def SafePoint (point : Address) : Prop :=
  point.toNat<31744 ∨ (97281≤point.toNat ∧ (point.toNat<196864 ∨ 196870≤point.toNat))

theorem boot_word_frame (memory : Memory) (offset value : Word) {point : Address}
    (safe : SafePoint point) : (write16 memory (physical 0x7c0 offset) value) point=memory point := by
  have location:=physical_boot_toNat offset
  have bound:=offset.isLt
  apply write16_interval_frame (lower:=31744) (upper:=97281)
  · rw [location];omega
  · rw [location];omega
  · rw [location];omega
  · rcases safe with low | high
    · exact Or.inl low
    · exact Or.inr high.1

theorem private_word_frame (memory : Memory) (offset value : Word)
    (lower : 256≤offset.toNat) (upper : offset.toNat≤260) {point : Address}
    (safe : SafePoint point) : (write16 memory (physical keyboardSegment offset) value) point=memory point := by
  have location : (physical keyboardSegment offset).toNat=196608+offset.toNat := by
    change (196608+offset.toNat)%1048576=196608+offset.toNat
    exact Nat.mod_eq_of_lt (by omega)
  apply write16_interval_frame (lower:=196864) (upper:=196870)
  · rw [location];omega
  · rw [location];omega
  · rw [location];omega
  · rcases safe with low | high
    · exact Or.inl (by omega)
    · exact high.2

/-- Every actual non-IRET instruction preserves every protected address for
all AF choices, using the actual three private stores and boot-stack writes. -/
theorem site_memory {before out : State} (loaded : HandlerCodeLoaded before.memory)
    (cs : before.segments .cs=keyboardSegment) (ss : before.segments .ss=0x7c0) (site : Site)
    (entry : before.ip=BitVec.ofNat 16 (siteOffset site))
    (privateDs : site=.save_si ∨ site=.save_cursor ∨ site=.save_key → before.segments .ds=keyboardSegment)
    (actual : ArchitectureCore.Step before out) (notIret : site≠.iret)
    (point : Address) (safe : SafePoint point) : out.memory point=before.memory point := by
  obtain ⟨instruction,length,decoded,action⟩:=actual
  have same:=Option.some.inj ((handler_site_decode loaded cs site entry).symm.trans decoded)
  rcases Prod.mk.inj same with ⟨rfl,rfl⟩
  cases site with
  | inc_sp_0 =>
    cases action with
    | base auxiliary =>
      change before.memory point=before.memory point
      rfl
  | inc_sp_1 =>
    cases action with
    | base auxiliary =>
      change before.memory point=before.memory point
      rfl
  | push_cs =>
    cases action with
    | base auxiliary =>
      change (write16 before.memory
        (physical (before.segments .ss) (before.regs .sp-2)) (before.segments .cs)) point=before.memory point
      rw [ss]
      exact boot_word_frame _ _ _ safe
  | pop_private_ds =>
    cases action with
    | base auxiliary =>
      change before.memory point=before.memory point
      rfl
  | save_si =>
    cases action with
    | base auxiliary =>
      change (write16 before.memory
        (physical (before.segments .ds) 258) (before.regs .si)) point=before.memory point
      rw [privateDs (Or.inl rfl)]
      exact private_word_frame _ _ _ (by decide) (by decide) safe
  | load_cursor =>
    cases action with
    | base auxiliary =>
      change before.memory point=before.memory point
      rfl
  | load_input_segment =>
    cases action with
    | base auxiliary =>
      change before.memory point=before.memory point
      rfl
  | push_input_segment =>
    cases action with
    | base auxiliary =>
      change (write16 before.memory
        (physical (before.segments .ss) (before.regs .sp-2)) (before.regs .ax)) point=before.memory point
      rw [ss]
      exact boot_word_frame _ _ _ safe
  | pop_input_ds =>
    cases action with
    | base auxiliary =>
      change before.memory point=before.memory point
      rfl
  | load_key =>
    cases action with
    | base auxiliary =>
      change before.memory point=before.memory point
      rfl
  | push_private_cs =>
    cases action with
    | base auxiliary =>
      change (write16 before.memory
        (physical (before.segments .ss) (before.regs .sp-2)) (before.segments .cs)) point=before.memory point
      rw [ss]
      exact boot_word_frame _ _ _ safe
  | pop_private_ds_after_key =>
    cases action with
    | base auxiliary =>
      change before.memory point=before.memory point
      rfl
  | save_cursor =>
    cases action with
    | base auxiliary =>
      change (write16 before.memory
        (physical (before.segments .ds) 256) (before.regs .si)) point=before.memory point
      rw [privateDs (Or.inr (Or.inl rfl))]
      exact private_word_frame _ _ _ (by decide) (by decide) safe
  | save_key =>
    cases action with
    | base auxiliary =>
      change (write16 before.memory
        (physical (before.segments .ds) 260) (before.regs .ax)) point=before.memory point
      rw [privateDs (Or.inr (Or.inr rfl))]
      exact private_word_frame _ _ _ (by decide) (by decide) safe
  | restore_si =>
    cases action with
    | base auxiliary =>
      change before.memory point=before.memory point
      rfl
  | load_return_ip =>
    cases action with
    | base auxiliary =>
      change before.memory point=before.memory point
      rfl
  | push_return_ip =>
    cases action with
    | base auxiliary =>
      change (write16 before.memory
        (physical (before.segments .ss) (before.regs .sp-2)) (before.regs .ax)) point=before.memory point
      rw [ss]
      exact boot_word_frame _ _ _ safe
  | restore_key =>
    cases action with
    | base auxiliary =>
      change before.memory point=before.memory point
      rfl
  | inc_sp_2 =>
    cases action with
    | base auxiliary =>
      change before.memory point=before.memory point
      rfl
  | inc_sp_3 =>
    cases action with
    | base auxiliary =>
      change before.memory point=before.memory point
      rfl
  | restore_ds =>
    cases action with
    | base auxiliary =>
      change before.memory point=before.memory point
      rfl
  | dec_sp_0 =>
    cases action with
    | base auxiliary =>
      change before.memory point=before.memory point
      rfl
  | dec_sp_1 =>
    cases action with
    | base auxiliary =>
      change before.memory point=before.memory point
      rfl
  | dec_sp_2 =>
    cases action with
    | base auxiliary =>
      change before.memory point=before.memory point
      rfl
  | dec_sp_3 =>
    cases action with
    | base auxiliary =>
      change before.memory point=before.memory point
      rfl
  | iret => exact False.elim (notIret rfl)

end SectorLisp.X86.FirmwareKeyboardProtectedMemory
#print axioms SectorLisp.X86.FirmwareKeyboardProtectedMemory.site_memory
