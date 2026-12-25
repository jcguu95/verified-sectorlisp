import SectorLisp.X86.KeyboardPhaseConversionKernelCheck
import SectorLisp.X86.KeyboardFirstStepKernelCheck

namespace SectorLisp.X86.FirmwareKeyboardInputRam
open FirmwareKeyboardProgramDraft FirmwareKeyboardFetchDraft FirmwareKeyboardCodeWriteDraft

/-- Bytes in the input segment are preserved independently of the queue model. -/
def InputRam (before out : State) : Prop :=
  ∀ address : Address,524288≤address.toNat → out.memory address=before.memory address

theorem InputRam.refl (before : State) : InputRam before before := fun _ _=>rfl

theorem InputRam.trans {before middle out : State} (first : InputRam before middle)
    (second : InputRam middle out) : InputRam before out :=
  fun address lower=>(second address lower).trans (first address lower)

theorem write_below {memory : Memory} (address : Address) (upper : address.toNat+1<524288)
    (value : Word) {point : Address} (lower : 524288≤point.toNat) :
    (write16 memory address value) point=memory point := by
  apply write16_frame
  · intro equal;have same:=congrArg BitVec.toNat equal;omega
  · intro equal
    have same:=congrArg BitVec.toNat equal
    have next : (address+1).toNat=address.toNat+1 := by
      change (address.toNat+1)%1048576=address.toNat+1
      exact Nat.mod_eq_of_lt (by omega)
    rw [next] at same;omega

theorem boot_write {memory : Memory} (offset value : Word) {point : Address}
    (lower : 524288≤point.toNat) :
    (write16 memory (physical 0x7c0 offset) value) point=memory point := by
  apply write_below _ _ value lower
  rw [physical_boot_toNat];have bound:=offset.isLt;omega

theorem private_write {memory : Memory} (offset value : Word) {point : Address}
    (lower : 524288≤point.toNat) :
    (write16 memory (physical keyboardSegment offset) value) point=memory point := by
  apply write_below _ _ value lower
  have bound:=offset.isLt
  have address : (physical keyboardSegment offset).toNat=196608+offset.toNat := by
    change (196608+offset.toNat)%1048576=196608+offset.toNat
    exact Nat.mod_eq_of_lt (by omega)
  rw [address];omega

/-- Every actual non-IRET handler instruction preserves the input region.
Only the three private stores require private DS; other instructions retain
arbitrary DS. All AF choices and boot stack offsets are covered. -/
theorem site_input_ram {before out : State} (loaded : HandlerCodeLoaded before.memory)
    (cs : before.segments .cs=keyboardSegment) (ss : before.segments .ss=0x7c0) (site : Site)
    (entry : before.ip=BitVec.ofNat 16 (siteOffset site))
    (privateDs : site=.save_si ∨ site=.save_cursor ∨ site=.save_key → before.segments .ds=keyboardSegment)
    (actual : ArchitectureCore.Step before out) (notIret : site≠.iret) : InputRam before out := by
  obtain ⟨instruction,length,decoded,action⟩:=actual
  have same:=Option.some.inj ((handler_site_decode loaded cs site entry).symm.trans decoded)
  rcases Prod.mk.inj same with ⟨rfl,rfl⟩
  intro point lower
  cases site with
  | inc_sp_0 =>
    cases action with
    | base auxiliary =>
      rfl
  | inc_sp_1 =>
    cases action with
    | base auxiliary =>
      rfl
  | push_cs =>
    cases action with
    | base auxiliary =>
      change (write16 before.memory
        (physical (before.segments .ss) (before.regs .sp-2)) (before.segments .cs)) point=before.memory point
      rw [ss]
      exact boot_write _ _ lower
  | pop_private_ds =>
    cases action with
    | base auxiliary =>
      rfl
  | save_si =>
    cases action with
    | base auxiliary =>
      change (write16 before.memory
        (physical (before.segments .ds) 258) (before.regs .si)) point=before.memory point
      rw [privateDs (Or.inl rfl)]
      exact private_write _ _ lower
  | load_cursor =>
    cases action with
    | base auxiliary =>
      rfl
  | load_input_segment =>
    cases action with
    | base auxiliary =>
      rfl
  | push_input_segment =>
    cases action with
    | base auxiliary =>
      change (write16 before.memory
        (physical (before.segments .ss) (before.regs .sp-2)) (before.regs .ax)) point=before.memory point
      rw [ss]
      exact boot_write _ _ lower
  | pop_input_ds =>
    cases action with
    | base auxiliary =>
      rfl
  | load_key =>
    cases action with
    | base auxiliary =>
      rfl
  | push_private_cs =>
    cases action with
    | base auxiliary =>
      change (write16 before.memory
        (physical (before.segments .ss) (before.regs .sp-2)) (before.segments .cs)) point=before.memory point
      rw [ss]
      exact boot_write _ _ lower
  | pop_private_ds_after_key =>
    cases action with
    | base auxiliary =>
      rfl
  | save_cursor =>
    cases action with
    | base auxiliary =>
      change (write16 before.memory
        (physical (before.segments .ds) 256) (before.regs .si)) point=before.memory point
      rw [privateDs (Or.inr (Or.inl rfl))]
      exact private_write _ _ lower
  | save_key =>
    cases action with
    | base auxiliary =>
      change (write16 before.memory
        (physical (before.segments .ds) 260) (before.regs .ax)) point=before.memory point
      rw [privateDs (Or.inr (Or.inr rfl))]
      exact private_write _ _ lower
  | restore_si =>
    cases action with
    | base auxiliary =>
      rfl
  | load_return_ip =>
    cases action with
    | base auxiliary =>
      rfl
  | push_return_ip =>
    cases action with
    | base auxiliary =>
      change (write16 before.memory
        (physical (before.segments .ss) (before.regs .sp-2)) (before.regs .ax)) point=before.memory point
      rw [ss]
      exact boot_write _ _ lower
  | restore_key =>
    cases action with
    | base auxiliary =>
      rfl
  | inc_sp_2 =>
    cases action with
    | base auxiliary =>
      rfl
  | inc_sp_3 =>
    cases action with
    | base auxiliary =>
      rfl
  | restore_ds =>
    cases action with
    | base auxiliary =>
      rfl
  | dec_sp_0 =>
    cases action with
    | base auxiliary =>
      rfl
  | dec_sp_1 =>
    cases action with
    | base auxiliary =>
      rfl
  | dec_sp_2 =>
    cases action with
    | base auxiliary =>
      rfl
  | dec_sp_3 =>
    cases action with
    | base auxiliary =>
      rfl
  | iret => exact False.elim (notIret rfl)

end SectorLisp.X86.FirmwareKeyboardInputRam
#print axioms SectorLisp.X86.FirmwareKeyboardInputRam.boot_write
#print axioms SectorLisp.X86.FirmwareKeyboardInputRam.site_input_ram
