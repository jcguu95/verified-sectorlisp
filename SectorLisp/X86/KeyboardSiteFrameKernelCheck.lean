import SectorLisp.X86.KeyboardPhaseConversionKernelCheck

namespace SectorLisp.X86.FirmwareKeyboardSiteFrame
open FirmwareKeyboardProgramDraft FirmwareKeyboardFetchDraft

/-- The handler touches AX, SI and SP; all other registers, all segments except
DS, and DF are preserved at every actual non-IRET site. -/
def Frame (before out : State) : Prop :=
  (∀ reg, reg≠.ax → reg≠.si → reg≠.sp → out.regs reg=before.regs reg) ∧
  (∀ segment, segment≠.ds → out.segments segment=before.segments segment) ∧
  out.flags.direction=before.flags.direction

theorem Frame.refl (before : State) : Frame before before := by
  exact ⟨fun _ _ _ _=>rfl,fun _ _=>rfl,rfl⟩

theorem Frame.trans {before middle out : State} (first : Frame before middle)
    (second : Frame middle out) : Frame before out := by
  exact ⟨fun reg ax si sp=>(second.1 reg ax si sp).trans (first.1 reg ax si sp),
    fun segment ds=>(second.2.1 segment ds).trans (first.2.1 segment ds),
    second.2.2.trans first.2.2⟩

theorem site_frame {before out : State} (loaded : HandlerCodeLoaded before.memory)
    (cs : before.segments .cs=keyboardSegment) (site : Site)
    (entry : before.ip=BitVec.ofNat 16 (siteOffset site))
    (actual : ArchitectureCore.Step before out) (notIret : site≠.iret) : Frame before out := by
  obtain ⟨instruction,length,decoded,action⟩:=actual
  have same:=Option.some.inj ((handler_site_decode loaded cs site entry).symm.trans decoded)
  rcases Prod.mk.inj same with ⟨rfl,rfl⟩
  cases site with
  | inc_sp_0 =>
    cases action with
    | base auxiliary =>
      refine ⟨?_,?_,rfl⟩
      · intro reg ax si sp
        cases reg <;> try contradiction
        all_goals rfl
      · intro segment ds
        cases segment <;> try contradiction
        all_goals rfl
  | inc_sp_1 =>
    cases action with
    | base auxiliary =>
      refine ⟨?_,?_,rfl⟩
      · intro reg ax si sp
        cases reg <;> try contradiction
        all_goals rfl
      · intro segment ds
        cases segment <;> try contradiction
        all_goals rfl
  | push_cs =>
    cases action with
    | base auxiliary =>
      refine ⟨?_,?_,rfl⟩
      · intro reg ax si sp
        cases reg <;> try contradiction
        all_goals rfl
      · intro segment ds
        cases segment <;> try contradiction
        all_goals rfl
  | pop_private_ds =>
    cases action with
    | base auxiliary =>
      refine ⟨?_,?_,rfl⟩
      · intro reg ax si sp
        cases reg <;> try contradiction
        all_goals rfl
      · intro segment ds
        cases segment <;> try contradiction
        all_goals rfl
  | save_si =>
    cases action with
    | base auxiliary =>
      refine ⟨?_,?_,rfl⟩
      · intro reg ax si sp
        cases reg <;> try contradiction
        all_goals rfl
      · intro segment ds
        cases segment <;> try contradiction
        all_goals rfl
  | load_cursor =>
    cases action with
    | base auxiliary =>
      refine ⟨?_,?_,rfl⟩
      · intro reg ax si sp
        cases reg <;> try contradiction
        all_goals rfl
      · intro segment ds
        cases segment <;> try contradiction
        all_goals rfl
  | load_input_segment =>
    cases action with
    | base auxiliary =>
      refine ⟨?_,?_,rfl⟩
      · intro reg ax si sp
        cases reg <;> try contradiction
        all_goals rfl
      · intro segment ds
        cases segment <;> try contradiction
        all_goals rfl
  | push_input_segment =>
    cases action with
    | base auxiliary =>
      refine ⟨?_,?_,rfl⟩
      · intro reg ax si sp
        cases reg <;> try contradiction
        all_goals rfl
      · intro segment ds
        cases segment <;> try contradiction
        all_goals rfl
  | pop_input_ds =>
    cases action with
    | base auxiliary =>
      refine ⟨?_,?_,rfl⟩
      · intro reg ax si sp
        cases reg <;> try contradiction
        all_goals rfl
      · intro segment ds
        cases segment <;> try contradiction
        all_goals rfl
  | load_key =>
    cases action with
    | base auxiliary =>
      refine ⟨?_,?_,rfl⟩
      · intro reg ax si sp
        cases reg <;> try contradiction
        all_goals rfl
      · intro segment ds
        cases segment <;> try contradiction
        all_goals rfl
  | push_private_cs =>
    cases action with
    | base auxiliary =>
      refine ⟨?_,?_,rfl⟩
      · intro reg ax si sp
        cases reg <;> try contradiction
        all_goals rfl
      · intro segment ds
        cases segment <;> try contradiction
        all_goals rfl
  | pop_private_ds_after_key =>
    cases action with
    | base auxiliary =>
      refine ⟨?_,?_,rfl⟩
      · intro reg ax si sp
        cases reg <;> try contradiction
        all_goals rfl
      · intro segment ds
        cases segment <;> try contradiction
        all_goals rfl
  | save_cursor =>
    cases action with
    | base auxiliary =>
      refine ⟨?_,?_,rfl⟩
      · intro reg ax si sp
        cases reg <;> try contradiction
        all_goals rfl
      · intro segment ds
        cases segment <;> try contradiction
        all_goals rfl
  | save_key =>
    cases action with
    | base auxiliary =>
      refine ⟨?_,?_,rfl⟩
      · intro reg ax si sp
        cases reg <;> try contradiction
        all_goals rfl
      · intro segment ds
        cases segment <;> try contradiction
        all_goals rfl
  | restore_si =>
    cases action with
    | base auxiliary =>
      refine ⟨?_,?_,rfl⟩
      · intro reg ax si sp
        cases reg <;> try contradiction
        all_goals rfl
      · intro segment ds
        cases segment <;> try contradiction
        all_goals rfl
  | load_return_ip =>
    cases action with
    | base auxiliary =>
      refine ⟨?_,?_,rfl⟩
      · intro reg ax si sp
        cases reg <;> try contradiction
        all_goals rfl
      · intro segment ds
        cases segment <;> try contradiction
        all_goals rfl
  | push_return_ip =>
    cases action with
    | base auxiliary =>
      refine ⟨?_,?_,rfl⟩
      · intro reg ax si sp
        cases reg <;> try contradiction
        all_goals rfl
      · intro segment ds
        cases segment <;> try contradiction
        all_goals rfl
  | restore_key =>
    cases action with
    | base auxiliary =>
      refine ⟨?_,?_,rfl⟩
      · intro reg ax si sp
        cases reg <;> try contradiction
        all_goals rfl
      · intro segment ds
        cases segment <;> try contradiction
        all_goals rfl
  | inc_sp_2 =>
    cases action with
    | base auxiliary =>
      refine ⟨?_,?_,rfl⟩
      · intro reg ax si sp
        cases reg <;> try contradiction
        all_goals rfl
      · intro segment ds
        cases segment <;> try contradiction
        all_goals rfl
  | inc_sp_3 =>
    cases action with
    | base auxiliary =>
      refine ⟨?_,?_,rfl⟩
      · intro reg ax si sp
        cases reg <;> try contradiction
        all_goals rfl
      · intro segment ds
        cases segment <;> try contradiction
        all_goals rfl
  | restore_ds =>
    cases action with
    | base auxiliary =>
      refine ⟨?_,?_,rfl⟩
      · intro reg ax si sp
        cases reg <;> try contradiction
        all_goals rfl
      · intro segment ds
        cases segment <;> try contradiction
        all_goals rfl
  | dec_sp_0 =>
    cases action with
    | base auxiliary =>
      refine ⟨?_,?_,rfl⟩
      · intro reg ax si sp
        cases reg <;> try contradiction
        all_goals rfl
      · intro segment ds
        cases segment <;> try contradiction
        all_goals rfl
  | dec_sp_1 =>
    cases action with
    | base auxiliary =>
      refine ⟨?_,?_,rfl⟩
      · intro reg ax si sp
        cases reg <;> try contradiction
        all_goals rfl
      · intro segment ds
        cases segment <;> try contradiction
        all_goals rfl
  | dec_sp_2 =>
    cases action with
    | base auxiliary =>
      refine ⟨?_,?_,rfl⟩
      · intro reg ax si sp
        cases reg <;> try contradiction
        all_goals rfl
      · intro segment ds
        cases segment <;> try contradiction
        all_goals rfl
  | dec_sp_3 =>
    cases action with
    | base auxiliary =>
      refine ⟨?_,?_,rfl⟩
      · intro reg ax si sp
        cases reg <;> try contradiction
        all_goals rfl
      · intro segment ds
        cases segment <;> try contradiction
        all_goals rfl
  | iret => exact False.elim (notIret rfl)

end SectorLisp.X86.FirmwareKeyboardSiteFrame
#print axioms SectorLisp.X86.FirmwareKeyboardSiteFrame.site_frame
