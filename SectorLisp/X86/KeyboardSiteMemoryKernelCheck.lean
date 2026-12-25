import SectorLisp.X86.KeyboardSiteProgressKernelCheck
import SectorLisp.X86.KeyboardFirstStepKernelCheck

namespace SectorLisp.X86.FirmwareKeyboardSiteMemory
open FirmwareKeyboardProgramDraft FirmwareKeyboardFetchDraft FirmwareKeyboardCodeWriteDraft

/-- Any real boot-stack word write lies below the handler image, including an
SP value whose16-bit addition would wrap. This proves code preservation only. -/
theorem boot_write {memory : Memory} (loaded : HandlerCodeLoaded memory) (offset value : Word) :
    HandlerCodeLoaded (write16 memory (physical 0x7c0 offset) value) := by
  have range:=offset.isLt
  apply handler_loaded_write16_away loaded
  · rw [physical_boot_toNat];omega
  · exact Or.inl (by rw [physical_boot_toNat];omega)

/-- Every actual non-IRET handler instruction preserves its loaded code.
Only the three private stores require private DS; other instructions retain
arbitrary DS. All AF choices and boot stack offsets are covered. -/
theorem site_code {before out : State} (loaded : HandlerCodeLoaded before.memory)
    (cs : before.segments .cs=keyboardSegment) (ss : before.segments .ss=0x7c0) (site : Site)
    (entry : before.ip=BitVec.ofNat 16 (siteOffset site))
    (privateDs : site=.save_si ∨ site=.save_cursor ∨ site=.save_key → before.segments .ds=keyboardSegment)
    (actual : ArchitectureCore.Step before out) (notIret : site≠.iret) : HandlerCodeLoaded out.memory := by
  obtain ⟨instruction,length,decoded,action⟩:=actual
  have same:=Option.some.inj ((handler_site_decode loaded cs site entry).symm.trans decoded)
  rcases Prod.mk.inj same with ⟨rfl,rfl⟩
  cases site with
  | inc_sp_0 =>
    cases action with
    | base auxiliary =>
      change HandlerCodeLoaded before.memory
      exact loaded
  | inc_sp_1 =>
    cases action with
    | base auxiliary =>
      change HandlerCodeLoaded before.memory
      exact loaded
  | push_cs =>
    cases action with
    | base auxiliary =>
      change HandlerCodeLoaded (write16 before.memory
        (physical (before.segments .ss) (before.regs .sp-2)) (before.segments .cs))
      rw [ss]
      exact boot_write loaded _ _
  | pop_private_ds =>
    cases action with
    | base auxiliary =>
      change HandlerCodeLoaded before.memory
      exact loaded
  | save_si =>
    cases action with
    | base auxiliary =>
      change HandlerCodeLoaded (write16 before.memory
        (physical (before.segments .ds) 258) (before.regs .si))
      rw [privateDs (Or.inl rfl)]
      exact handler_loaded_private_write16 loaded _ _ (by decide)
  | load_cursor =>
    cases action with
    | base auxiliary =>
      change HandlerCodeLoaded before.memory
      exact loaded
  | load_input_segment =>
    cases action with
    | base auxiliary =>
      change HandlerCodeLoaded before.memory
      exact loaded
  | push_input_segment =>
    cases action with
    | base auxiliary =>
      change HandlerCodeLoaded (write16 before.memory
        (physical (before.segments .ss) (before.regs .sp-2)) (before.regs .ax))
      rw [ss]
      exact boot_write loaded _ _
  | pop_input_ds =>
    cases action with
    | base auxiliary =>
      change HandlerCodeLoaded before.memory
      exact loaded
  | load_key =>
    cases action with
    | base auxiliary =>
      change HandlerCodeLoaded before.memory
      exact loaded
  | push_private_cs =>
    cases action with
    | base auxiliary =>
      change HandlerCodeLoaded (write16 before.memory
        (physical (before.segments .ss) (before.regs .sp-2)) (before.segments .cs))
      rw [ss]
      exact boot_write loaded _ _
  | pop_private_ds_after_key =>
    cases action with
    | base auxiliary =>
      change HandlerCodeLoaded before.memory
      exact loaded
  | save_cursor =>
    cases action with
    | base auxiliary =>
      change HandlerCodeLoaded (write16 before.memory
        (physical (before.segments .ds) 256) (before.regs .si))
      rw [privateDs (Or.inr (Or.inl rfl))]
      exact handler_loaded_private_write16 loaded _ _ (by decide)
  | save_key =>
    cases action with
    | base auxiliary =>
      change HandlerCodeLoaded (write16 before.memory
        (physical (before.segments .ds) 260) (before.regs .ax))
      rw [privateDs (Or.inr (Or.inr rfl))]
      exact handler_loaded_private_write16 loaded _ _ (by decide)
  | restore_si =>
    cases action with
    | base auxiliary =>
      change HandlerCodeLoaded before.memory
      exact loaded
  | load_return_ip =>
    cases action with
    | base auxiliary =>
      change HandlerCodeLoaded before.memory
      exact loaded
  | push_return_ip =>
    cases action with
    | base auxiliary =>
      change HandlerCodeLoaded (write16 before.memory
        (physical (before.segments .ss) (before.regs .sp-2)) (before.regs .ax))
      rw [ss]
      exact boot_write loaded _ _
  | restore_key =>
    cases action with
    | base auxiliary =>
      change HandlerCodeLoaded before.memory
      exact loaded
  | inc_sp_2 =>
    cases action with
    | base auxiliary =>
      change HandlerCodeLoaded before.memory
      exact loaded
  | inc_sp_3 =>
    cases action with
    | base auxiliary =>
      change HandlerCodeLoaded before.memory
      exact loaded
  | restore_ds =>
    cases action with
    | base auxiliary =>
      change HandlerCodeLoaded before.memory
      exact loaded
  | dec_sp_0 =>
    cases action with
    | base auxiliary =>
      change HandlerCodeLoaded before.memory
      exact loaded
  | dec_sp_1 =>
    cases action with
    | base auxiliary =>
      change HandlerCodeLoaded before.memory
      exact loaded
  | dec_sp_2 =>
    cases action with
    | base auxiliary =>
      change HandlerCodeLoaded before.memory
      exact loaded
  | dec_sp_3 =>
    cases action with
    | base auxiliary =>
      change HandlerCodeLoaded before.memory
      exact loaded
  | iret => exact False.elim (notIret rfl)

end SectorLisp.X86.FirmwareKeyboardSiteMemory
#print axioms SectorLisp.X86.FirmwareKeyboardSiteMemory.boot_write
#print axioms SectorLisp.X86.FirmwareKeyboardSiteMemory.site_code
